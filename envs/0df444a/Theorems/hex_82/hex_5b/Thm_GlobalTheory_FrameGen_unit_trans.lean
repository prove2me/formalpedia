-- Prove2me | Theorems.hex_82.hex_5b.Thm_GlobalTheory_FrameGen_unit_trans
-- name    : GlobalTheory.FrameGen.unit_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:34:35.246059+00:00
-- url     : https://prove2.me/theorems/825b5bba-26f5-581d-b887-fbdbd265c5fb
-- title:
--   Frame Gen: unit trans
-- statement:
--   The Frame Gen construction uses the unit trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L334-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGenOfFrames.lean#L334-L355

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}

theorem GlobalTheory.FrameGen.unit_trans (hL : L.IsLB) (Am : AmpFrames G L N) {Y : Scheme.{0}} {x : Y ⟶ Z}
    {θ : LB.Sec (LPow G L ((1 : ℕ) : ℤ) (Over.mk x))} {f : Fin Am.n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))}
    (hθ : BasisAlong G L 1 (𝟙 _) (fun _ : Fin 1 => θ)) (hf : BasisAlong G L N (𝟙 _) f) {i j : Am.A.ι}
    (hi : ∀ t, x t ∈ Am.A.U i) (hj : ∀ t, x t ∈ Am.A.U j)
    {xi : Over.mk x ⟶ Over.mk (Am.A.U i).ι} {xj : Over.mk x ⟶ Over.mk (Am.A.U j).ι}
    {C C' : GL (Fin 1) Γ(Y, ⊤)} {M M' : GL (Fin Am.n) Γ(Y, ⊤)}
    (hC : Rel G L 1 xi (fun _ : Fin 1 => Am.th i) (𝟙 _) (fun _ : Fin 1 => θ) C.val)
    (hC' : Rel G L 1 xj (fun _ : Fin 1 => Am.th j) (𝟙 _) (fun _ : Fin 1 => θ) C'.val)
    (hM : Rel G L N xi (Am.b i) (𝟙 _) f M.val) (hM' : Rel G L N xj (Am.b j) (𝟙 _) f M'.val)
    {Y' : Scheme.{0}} (r : Y' ⟶ Y) (z : Y') :
    gm r z ⊤ (Matrix.GeneralLinearGroup.det C ^ Am.r * Matrix.GeneralLinearGroup.det M ^ Am.s) =
      gm (r ≫ x) z _ (Am.A.g i j) *
        gm r z ⊤ (Matrix.GeneralLinearGroup.det C' ^ Am.r * Matrix.GeneralLinearGroup.det M' ^ Am.s) := by sorry
