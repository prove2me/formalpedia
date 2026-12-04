-- Prove2me | Theorems.hex_69.hex_06.Thm_UpperTheory_Cb_hodgePull_hodgeTrace_eq_sum_restrict_open
-- name    : UpperTheory.Cb.hodgePull_hodgeTrace_eq_sum_restrict_open
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:23.736144+00:00
-- url     : https://prove2.me/theorems/690647f0-e9ac-5b2f-900d-d22e20aac3e2
-- title:
--   Cb: hodge Pull hodge Trace eq sum restrict open
-- statement:
--   The Cb construction uses the hodge Pull hodge Trace eq sum restrict open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HodgePullHodgeTraceEqSumRestrictOpen.lean#L128-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HodgePullHodgeTraceEqSumRestrictOpen.lean#L128-L170

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HodgeTraceEqSumClopenDecomposition
import Definitions.hex_bb.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HodgePullHodgeTraceEqSumRestrictOpen
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1

theorem UpperTheory.Cb.hodgePull_hodgeTrace_eq_sum_restrict_open :
    ∀ (Z Y : Scheme.{0}) (s : Z ⟶ Sp ℂ) (s' : Y ⟶ Sp ℂ) (c : Y ⟶ Z) [IsFinite c] [Etale c] (h : c ≫ s = s') (V : Z.Opens) (M : Type) [Fintype M] (W : M → Y.Opens), (∀ i j, i ≠ j → W i ⊓ W j = ⊥) → iSup W = c ⁻¹ᵁ V → ∀ (cm : ∀ m, (W m).toScheme ⟶ V.toScheme) (hcm : ∀ m, cm m ≫ V.ι = (W m).ι ≫ c) (hf : ∀ m, IsFinite (cm m)) (he : ∀ m, Etale (cm m)) (a b : ℕ) (w : hodgeH s' a b), hodgePull (f := V.ι) (s' := V.ι ≫ s) rfl a b (hodgeTrace h a b w) = ∑ m, (haveI := hf m; haveI := he m; hodgeTrace (f := cm m) (s := V.ι ≫ s) (s' := (W m).ι ≫ s') (by rw [← Category.assoc, hcm m, Category.assoc, h]) a b (hodgePull (f := (W m).ι) rfl a b w)) := by sorry
