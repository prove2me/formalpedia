-- Prove2me | Theorems.hex_9b.hex_95.Thm_GlobalTheory_EndOnTorsion_point_eq_of_minors
-- name    : GlobalTheory.EndOnTorsion.point_eq_of_minors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:03:56.877497+00:00
-- url     : https://prove2.me/theorems/9b95ce14-667e-5b47-a50e-63959826bcc1
-- title:
--   End On Torsion: point eq of minors
-- statement:
--   The End On Torsion construction uses the point eq of minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean#L115-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean#L115-L156

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {X Y : Scheme.{0}}
variable {F : Type} [Field F]

theorem GlobalTheory.EndOnTorsion.point_eq_of_minors {K : Type} [Field K] (p : X ⟶ Sp K) {M : LB X} {σ : Type} (s : σ → M.Sec)
    (hcov : ⨆ i, nonzeroLocus (s i) = ⊤) (haff : ∀ i, IsAffineOpen (nonzeroLocus (s i)))
    (r : ∀ i, σ → Γ(X, nonzeroLocus (s i)))
    (hr : ∀ i j k, resG X (inf_le_right : nonzeroLocus (s i) ⊓ M.U k ≤ _) ((s j).f k) =
      resG X inf_le_left (r i j) * resG X inf_le_right ((s i).f k))
    (hgen : ∀ i (f : Γ(X, nonzeroLocus (s i))), ∃ G : MvPolynomial σ K,
      f = MvPolynomial.eval₂ (constHom p _) (r i) G)
    (x x' : Sp F ⟶ X) (hp : x ≫ p = x' ≫ p) (k k' : M.ι) (hk : ⊤ ≤ x ⁻¹ᵁ M.U k) (hk' : ⊤ ≤ x' ⁻¹ᵁ M.U k')
    (h : ∀ i j, val x _ hk ((s i).f k) * val x' _ hk' ((s j).f k') =
      val x _ hk ((s j).f k) * val x' _ hk' ((s i).f k')) : x = x' := by sorry
