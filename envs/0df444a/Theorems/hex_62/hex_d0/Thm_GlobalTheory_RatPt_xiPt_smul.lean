-- Prove2me | Theorems.hex_62.hex_d0.Thm_GlobalTheory_RatPt_xiPt_smul
-- name    : GlobalTheory.RatPt.xiPt_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:43:02.674933+00:00
-- url     : https://prove2.me/theorems/62d0cd01-6d0d-5400-852b-35eb4d5e990a
-- title:
--   Rat Pt: xi Pt smul
-- statement:
--   The Rat Pt construction uses the xi Pt smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicDatumRationalInvarianceOfKernelChain.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicDatumRationalInvarianceOfKernelChain.lean#L27-L38

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalUnitaryOrthonormalCoordsIsColumnIsometryStatement
import Definitions.hex_8a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointLatticeMovedRationalIsometryStatement
import Definitions.hex_9e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointFramesMoveRationalIsometryStatement
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelPrimeFunctionalsMoveRationalIsometryStatement
import Definitions.hex_ee.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometriesStatement
import Definitions.hex_fe.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixStepDatumEquivariantRationalUnitaryStatement
import Definitions.hex_24.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepDatumRationalUnitaryEquivariantStatement
import Definitions.hex_e9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumEquivariantRationalUnitaryStatement
import Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChain
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.RatPt

theorem GlobalTheory.RatPt.xiPt_smul : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
    ∀ i (hi : i + 1 ≤ D.R.m) β β' (x : UA D i (Nat.le_of_succ_le hi)) (x' : UA D (i + 1) hi) p p',
      IsPtAd A a i (Nat.le_of_succ_le hi) β x p → IsPtAd A a (i + 1) hi β' x' p' →
      ∀ (g : UF t.X.E (D.R.N i)) (g' : UF t.X.E (D.R.N (i + 1))) (w : HomE t.X.E (D.R.N i) (D.R.N (i + 1))),
      xiPt A i hi β β' (((g, 1, 1) : UF t.X.E (D.R.N i) × GLG t.X.E (D.R.N i) t.Pr.vGs × GLQ t.X.E (D.R.N i) (QE t.sel (t.tup μ : Chr t.X.F t.X.E t.X.K))) • p)
        (((g', 1, 1) : UF t.X.E (D.R.N (i + 1)) × GLG t.X.E (D.R.N (i + 1)) t.Pr.vGs × GLQ t.X.E (D.R.N (i + 1)) (QE t.sel (t.tup μ : Chr t.X.F t.X.E t.X.K))) • p')
        (g'.1.toLinearMap ∘ₗ w ∘ₗ g.1.symm.toLinearMap) = xiPt A i hi β β' p p' w) := by sorry
