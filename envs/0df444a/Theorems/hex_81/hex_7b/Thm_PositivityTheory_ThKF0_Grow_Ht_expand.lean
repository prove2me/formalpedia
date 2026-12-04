-- Prove2me | Theorems.hex_81.hex_7b.Thm_PositivityTheory_ThKF0_Grow_Ht_expand
-- name    : PositivityTheory.ThKF0.Grow.Ht.expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:26.370471+00:00
-- url     : https://prove2.me/theorems/817bb491-3d89-5c4a-9a31-84043a53d679
-- title:
--   Ht: expand
-- statement:
--   The Ht construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L188-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L188-L194

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKF0.Grow.Ht.expand {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] (β : Module.Basis ι R A) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    M = ∑ p : Fin n × Fin n × ι, β.repr (M p.1 p.2.1) p.2.2 • Matrix.single p.1 p.2.1 (β p.2.2) := by sorry
