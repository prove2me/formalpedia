-- Prove2me | Theorems.hex_8c.hex_88.Thm_GlobalTheory_EigenGerm_gs_div_mul
-- name    : GlobalTheory.EigenGerm.gs_div_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:42:57.576751+00:00
-- url     : https://prove2.me/theorems/8c88d190-60cf-59a0-8462-9809df283c29
-- title:
--   Eigen Germ: gs div mul
-- statement:
--   The Eigen Germ construction uses the gs div mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivativeCongruenceGermIntegralTranslate.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivativeCongruenceGermIntegralTranslate.lean#L116-L128

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)

theorem GlobalTheory.EigenGerm.gs_div_mul {X Z : Scheme.{0}} {L : LB X} (f : X ⟶ X) {N q : ℕ} (k : ℕ) (j : L.ι)
    (mu : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 X, f] ![(N : ℤ), -1])) (σ : H0 L q)
    (hle : LB.wchart L ![𝟙 X, f] (fun _ => j) ≤ LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => j))
    (m : Γ(X, LB.wchart L ![𝟙 X, f] (fun _ => j))ˣ) (hm : m = mu.s (fun _ => j))
    (s : Γ(X, LB.wchart L ![𝟙 X, f] (fun _ => j)))
    (hs : s * m.val ^ k = (X.presheaf.map (homOfLE hle).op).hom (σ.f (fun _ => j)))
    (ψ : Z ⟶ X) (z : Z) (hz : ψ z ∈ LB.wchart L ![𝟙 X, f] (fun _ => j)) {J : (Z ⟶ X) → L.ι}
    (hJ : ∀ χ : Z ⟶ X, χ z ∈ L.U j → J χ = j) :
    sval σ ψ z J = gs ψ z (LB.wchart L ![𝟙 X, f] (fun _ => j)) s * (val mu ψ z J).val ^ k := by sorry
