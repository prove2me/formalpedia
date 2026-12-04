-- Prove2me | Theorems.hex_c3.hex_78.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_at_entry
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.at_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:58.283023+00:00
-- url     : https://prove2.me/theorems/c378dbc2-25dd-5b3b-9196-75706836e7c3
-- title:
--   Cayley Transform Darboux: at entry
-- statement:
--   The Cayley Transform Darboux construction uses the at entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean#L60-L61

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.at_entry {m n : Type} {M : Matrix m n (AE F E)} (h : At (evI F) M) (i j) : M i j ∈ atI F E := by sorry
