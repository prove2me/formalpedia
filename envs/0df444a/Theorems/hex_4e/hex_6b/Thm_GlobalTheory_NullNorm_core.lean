-- Prove2me | Theorems.hex_4e.hex_6b.Thm_GlobalTheory_NullNorm_core
-- name    : GlobalTheory.NullNorm.core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:42.830906+00:00
-- url     : https://prove2.me/theorems/4e6bc060-07a7-5f42-975d-cd5da742d9df
-- title:
--   Null Norm: core
-- statement:
--   The Null Norm construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormNullValEqNormTheta.lean#L85-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormNullValEqNormTheta.lean#L85-L207

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormGenEqConstMul
import Definitions.hex_07.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.NullNorm

theorem GlobalTheory.NullNorm.core {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] (L : RigLB A) (x : Sp ℂ ⟶ S)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ex : V → (Over.mk x ⟶ A))
    (hadd : ∀ z w, ex (z + w) = ex z * ex w) (ν : L.L.ι → V → ℝ)
    (hpos : ∀ j z, ⊤ ≤ (ex z).left ⁻¹ᵁ L.L.U j → 0 < ν j z)
    (h0 : ∀ j, ⊤ ≤ (ex 0).left ⁻¹ᵁ L.L.U j →
      ν j 0 = ‖valAt' x ((L.L.pull (eSec A)).U (fun _ => j)) (L.rig.s (fun _ => j)).val‖)
    (hper : ∀ j a, ex a = 1 → ⊤ ≤ (ex 0).left ⁻¹ᵁ L.L.U j → ν j a = ν j 0)
    (hiso : ∀ (m : Fin 2 → ((Over.mk x ⊗ A).left ⟶ A.left)) (ε n : Fin 2 → ℤ) (a : Fin 2 → V)
      (α : LB.Gen (LB.LinComb L.L m ε)), α.IsGen → ∑ k, ε k * n k ^ 2 = 0 →
      (∀ k z, (Out.ptSecT A (ex z)).left ≫ m k = (ex ((n k : ℂ) • z + a k)).left) →
      ∃ C : ℝ, 0 < C ∧ ∀ (z : V) (j : Fin 2 → L.L.ι), (∀ k, ⊤ ≤ (ex ((n k : ℂ) • z + a k)).left ⁻¹ᵁ L.L.U (j k)) →
        ‖valAt' (Out.ptSecT A (ex z)).left ((LB.LinComb L.L m ε).U j) (α.s j).val‖ =
          C * ∏ k, ν (j k) ((n k : ℂ) • z + a k) ^ ε k)
    {N : ℕ} (hN : N ≠ 0) (s : LB.Sec (Out.LPow A L.L 1 (Over.mk x))) (t : V → ℝ)
    (hs : ∀ j z, ⊤ ≤ (ex z).left ⁻¹ᵁ L.L.U j →
      ‖valAt' (Out.ptSecT A (ex z)).left ((Out.LPow A L.L 1 (Over.mk x)).U (fun _ => j)) (s.f (fun _ => j))‖ =
        t z * ν j z)
    (z : V) (hz : ex z ^ (N ^ 2) = 1) (w : ℂ) (F : LB.Sec (Out.LPow A L.L ((N : ℤ) ^ 2) (Over.mk x)))
    (hF : IsVtOver A L N (fun q => q = ex z) s (ex z ^ N) F)
    (hw : Out.IsValueAt A L.L ((N : ℤ) ^ 2) F 1 (Out.rigT A L.L L.rig (Over.mk x) ((N : ℤ) ^ 2)) (toΓ ℂ w)) :
    ‖w‖ = t ((N : ℂ) • z) := by sorry
