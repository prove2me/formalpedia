-- Prove2me | Theorems.hex_a0.hex_4e.Thm_GlobalTheory_ZH_TestSpan_norm_mul_le_of_irreducible
-- name    : GlobalTheory.ZH.TestSpan.norm_mul_le_of_irreducible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:29:10.045468+00:00
-- url     : https://prove2.me/theorems/a04e3b3e-b229-5b4f-a6a6-66ded3b16d06
-- title:
--   Test Span: norm mul le of irreducible
-- statement:
--   The Test Span construction uses the norm mul le of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L32-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean#L32-L142

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestSpan
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]

theorem GlobalTheory.ZH.TestSpan.norm_mul_le_of_irreducible {I : Type} (P : Matrix J J (OO p)) (hP : P * P = P) (s : Set I)
    (A : I → Matrix J J (OO p)) (hcomm : ∀ h ∈ s, P * A h = A h * P)
    (hirr : ∀ W : Submodule (kb p) (J → kb p),
      (∀ v ∈ W, (P.map (IsLocalRing.residue (OO p))).mulVec v = v) →
      (∀ h ∈ s, ∀ v ∈ W, ((A h).map (IsLocalRing.residue (OO p))).mulVec v ∈ W) →
      W = ⊥ ∨ ∀ v, (P.map (IsLocalRing.residue (OO p))).mulVec v = v → v ∈ W)
    (M : Submodule (OO p) (J → PadicAlgCl p))
    (hM : ∀ h ∈ s, ∀ e ∈ M, ((A h).map (OO p).subtype).mulVec e ∈ M)
    (x : J → PadicAlgCl p) (δ ε : ℝ) (hε : 0 < ε) (hx : ∀ e ∈ M, ‖e ⬝ᵥ x‖ ≤ δ)
    (hle : ∀ i, ‖∑ j, (P j i : PadicAlgCl p) * x j‖ ≤ ε) (i₁ : J) (hge : ε ≤ ‖∑ j, (P j i₁ : PadicAlgCl p) * x j‖)
    (v : J → PadicAlgCl p) (hv : v ∈ M) (hPv : (P.map (OO p).subtype).mulVec v = v) (j : J) :
    ‖v j‖ * ε ≤ δ := by sorry
