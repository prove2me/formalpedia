-- Prove2me | Theorems.hex_70.hex_ce.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_inv_at
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.inv_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:48.935287+00:00
-- url     : https://prove2.me/theorems/70ce7f27-bb1d-5135-b13b-72fecfa13d3e
-- title:
--   Cayley Transform Darboux: inv at
-- statement:
--   The Cayley Transform Darboux construction uses the inv at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean#L78-L80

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

theorem PositivityTheory.ThKG.CayleyTransformDarboux.inv_at {t : (AE F E)ˣ} (h : (t : AE F E) - 1 ∈ atI F E) : ((t⁻¹ : (AE F E)ˣ) : AE F E) - 1 ∈ atI F E := by sorry
