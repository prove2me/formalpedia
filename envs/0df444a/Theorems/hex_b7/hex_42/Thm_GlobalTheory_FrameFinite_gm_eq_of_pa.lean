-- Prove2me | Theorems.hex_b7.hex_42.Thm_GlobalTheory_FrameFinite_gm_eq_of_pa
-- name    : GlobalTheory.FrameFinite.gm_eq_of_pa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:34:25.906126+00:00
-- url     : https://prove2.me/theorems/b742b2d2-7578-569d-8547-92639a65fa2c
-- title:
--   Frame Finite: gm eq of pa
-- statement:
--   The Frame Finite construction uses the gm eq of pa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteOfAmpleDeterminantFramesPullback.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsFiniteOfAmpleDeterminantFramesPullback.lean#L28-L39

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis

theorem GlobalTheory.FrameFinite.gm_eq_of_pa {X Z : Scheme.{0}} (q : X ⟶ Z) {W V V' : X.Opens} {U : Z.Opens} (l₁ : W ≤ V) (l₂ : W ≤ V')
    (l₃ : W ≤ q ⁻¹ᵁ U) (u : Γ(X, V)ˣ) (u' : Γ(X, V')ˣ) (g : Γ(Z, U)ˣ) (l₄ : ⊤ ≤ (W.ι ≫ q) ⁻¹ᵁ U)
    (h : pa W.ι (top_le l₁) u.val = pa (W.ι ≫ q) l₄ g.val * pa W.ι (top_le l₂) u'.val) (x : X) (hx : x ∈ W) :
    gm (𝟙 X) x V u = gm (𝟙 X ≫ q) x U g * gm (𝟙 X) x V' u' := by sorry
