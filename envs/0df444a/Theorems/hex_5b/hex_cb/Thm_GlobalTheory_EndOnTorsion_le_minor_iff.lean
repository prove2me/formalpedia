-- Prove2me | Theorems.hex_5b.hex_cb.Thm_GlobalTheory_EndOnTorsion_le_minor_iff
-- name    : GlobalTheory.EndOnTorsion.le_minor_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:02:24.715308+00:00
-- url     : https://prove2.me/theorems/5bcb9c5c-648d-5a2e-9b6d-1572c0352cbd
-- title:
--   End On Torsion: le minor iff
-- statement:
--   The End On Torsion construction uses the le minor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/EqOfAgreeOnTorsion.lean#L100-L113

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

theorem GlobalTheory.EndOnTorsion.le_minor_iff {M : LB X} (f f' : Y ⟶ X) (s t : M.Sec) (z : Sp F ⟶ Y) {x x' : Sp F ⟶ X} (hx : z ≫ f = x)
    (hx' : z ≫ f' = x') (k k' : M.ι) (hk : ⊤ ≤ x ⁻¹ᵁ M.U k) (hk' : ⊤ ≤ x' ⁻¹ᵁ M.U k') :
    ⊤ ≤ z ⁻¹ᵁ nonzeroLocus (minor f f' s t) ↔
      val x _ hk (s.f k) * val x' _ hk' (t.f k') ≠ val x _ hk (t.f k) * val x' _ hk' (s.f k') := by sorry
