-- Prove2me | Theorems.hex_8c.hex_9a.Thm_GlobalTheory_PointDiff_diff_all
-- name    : GlobalTheory.PointDiff.diff_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:08:30.405751+00:00
-- url     : https://prove2.me/theorems/8c9a268f-c26c-5313-b8a4-b7e5a111c130
-- title:
--   Point Diff: diff all
-- statement:
--   The Point Diff construction uses the diff all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/PointDiff.lean#L152-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/PointDiff.lean#L152-L186

import Mathlib
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLawsOfSignature
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelExistsAfterBaseChange
import Definitions.hex_71.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionNeZeroAtNumberFieldPointStatement
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbAtSurj
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAbelianGaloisHost
import Definitions.hex_37.hex_c3.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentFamiliesDistinctEmbeddingsIndependent
import Definitions.hex_b0.hex_e7.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanSectionValuationBound
import Definitions.hex_6c.hex_24.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanSectionOnComponent
import Definitions.hex_b9.hex_2e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_PointDiff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open GlobalTheory GlobalTheory.PointDiff
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.PointDiff.diff_all (hS : FlatDegreeSt) (hH : EigenvectorLieDegree.IsHostField H) [NeZero H.d] (χ : DirichletCharacter ℂ H.d)
    (hχ : IsKroneckerChar χ) (h1 : ∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0) {Dw : Datum H} (hpq : 1 ≤ Dw.p + Dw.q)
    {l : Level H} (c : Coeff l) {K : Type} [Field K] [NumberField K] (j : c.F →+* K)
    (o : Obj Dw l (baseKA l) (spMap j ≫ spMap (IntermediateField.inclusion c.le).toRingHom)) (τ : Psi H) :
    Diff (((Dw.p : ℝ) - Dw.q) / 2 * (GlobalTheory.CM.logOm E χ).re) o.t (EigenvectorLieDegree.embIn c j τ.1) (EigenvectorLieDegree.embIn c j (conjEmb τ.1))
      (Dw.mult τ.1) (Dw.mult (conjEmb τ.1)) := by sorry
