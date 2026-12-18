-- Prove2me | Theorems.hex_8d.hex_e5.Thm_GlobalTheory_FlatDetModel_lin_elim
-- name    : GlobalTheory.FlatDetModel.lin_elim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:38:15.192282+00:00
-- url     : https://prove2.me/theorems/8de5d774-0e54-5cb7-a814-751dda40e621
-- title:
--   Flat Det Model: lin elim
-- statement:
--   The Flat Det Model construction uses the lin elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLineArithmeticIntersectionNumber.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLineArithmeticIntersectionNumber.lean#L37-L39

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinAddSmul
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishRealOfVanishInt
import Definitions.hex_a7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfSmooth
import Definitions.hex_2a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatModelNumeratorBoundStatement
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLineArithmeticIntersectionNumber
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_9e.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_lin
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lin
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_0c.hex_9b.Thm_GlobalTheory_TorsionCompare_UniversalJets_rename
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.FlatDetModel

theorem GlobalTheory.FlatDetModel.lin_elim {ι : Type} [Fintype ι] (b : ι → ℝ) :
    lin (fun o : Option ι => o.elim 0 b) = rename some (lin b) := by sorry
