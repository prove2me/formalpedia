-- Prove2me | Theorems.hex_67.hex_20.Thm_GlobalTheory_IsomModN_exists_isometry_mod
-- name    : GlobalTheory.IsomModN.exists_isometry_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:12:28.515146+00:00
-- url     : https://prove2.me/theorems/672082fd-4f78-55f1-a743-55e275332165
-- title:
--   Isom Mod N: exists isometry mod
-- statement:
--   The Isom Mod N construction uses the exists isometry mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L206-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsIsometryModPrimePow.lean#L206-L251

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.IsomModN.exists_isometry_mod {G G' : Matrix (Fin r) (Fin r) E} {L L' : Submodule (𝓞 E) (Fin r → E)}
    (hL : ReciprocityTheory.MultiplicativeHeights.IsLattice L) (hL' : ReciprocityTheory.MultiplicativeHeights.IsLattice L') {M : Submodule (𝓞 E) (Fin 1 → E)}
    (hM : ReciprocityTheory.MultiplicativeHeights.IsLattice M) (h : ∀ x ∈ L', ∀ y ∈ L', (fun _ => herm G' x y) ∈ M)
    (hγ : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), ∃ γ, IsLocalIsometry v G' L' G L γ) {n : ℕ} (hn : 0 < n) :
    ∃ f : L →ₗ[𝓞 E] L', ((∀ a, (∃ e, f a = n • e) ↔ ∃ e, a = n • e) ∧ ∀ a', ∃ a e, a' = f a + n • e) ∧
      ∀ a a' : L, ∃ m ∈ M, herm G' (f a) (f a') - herm G a a' = n • m 0 := by sorry
