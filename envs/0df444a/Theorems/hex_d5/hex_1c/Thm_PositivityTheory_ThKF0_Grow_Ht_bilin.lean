-- Prove2me | Theorems.hex_d5.hex_1c.Thm_PositivityTheory_ThKF0_Grow_Ht_bilin
-- name    : PositivityTheory.ThKF0.Grow.Ht.bilin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:48.410569+00:00
-- url     : https://prove2.me/theorems/d51c7692-d7b1-5d55-859c-65cf73fea68b
-- title:
--   Ht: bilin
-- statement:
--   The Ht construction uses the bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L196-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L196-L207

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

theorem PositivityTheory.ThKF0.Grow.Ht.bilin {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] (β : Module.Basis ι R A) {n d : ℕ}
    (l : Matrix (Fin n) (Fin d) A →ₗ[R] R) (u : Matrix (Fin n) (Fin d) A) (M : Matrix (Fin n) (Fin n) A)
    (N : Matrix (Fin d) (Fin d) A) : l (M * u * Nᵀ) = ∑ p : (Fin n × Fin n × ι) × (Fin d × Fin d × ι),
      β.repr (M p.1.1 p.1.2.1) p.1.2.2 * β.repr (N p.2.1 p.2.2.1) p.2.2.2 *
        l (Matrix.single p.1.1 p.1.2.1 (β p.1.2.2) * u * (Matrix.single p.2.1 p.2.2.1 (β p.2.2.2))ᵀ) := by sorry
