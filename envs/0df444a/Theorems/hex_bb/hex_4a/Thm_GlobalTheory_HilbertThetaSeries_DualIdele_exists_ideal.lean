-- Prove2me | Theorems.hex_bb.hex_4a.Thm_GlobalTheory_HilbertThetaSeries_DualIdele_exists_ideal
-- name    : GlobalTheory.HilbertThetaSeries.DualIdele.exists_ideal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:45:50.789728+00:00
-- url     : https://prove2.me/theorems/bb4a738b-05d5-5e73-9f2c-191c9c5b1916
-- title:
--   Dual Idele: exists ideal
-- statement:
--   The Dual Idele construction uses the exists ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/CountSpanInt.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/CountSpanInt.lean#L40-L51

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_CountSpanInt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f7.hex_b8.Thm_Formalism_L2_Ker_Nbr_count
import Theorems.hex_b2.hex_5f.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_count
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_c5.hex_b8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_count
import Theorems.hex_03.hex_43.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_count
import Theorems.hex_21.hex_25.Thm_GlobalTheory_CMLattice_exists_ideal
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_ConjCurve_exists_ideal
import Theorems.hex_ed.hex_05.Thm_GlobalTheory_FieldSize_RayDegree_exists_ideal
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_exists_ideal
import Theorems.hex_e3.hex_cc.Thm_GlobalTheory_Published_IdealInvariantsOneOrbitSt_exists_ideal
import Theorems.hex_14.hex_d1.Thm_GlobalTheory_StabFlat_exists_ideal
import Theorems.hex_87.hex_e3.Thm_GlobalTheory_TrivRep_exists_ideal
import Theorems.hex_02.hex_de.Thm_PI_WeylForKWork_DimensionInduction_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DualIdele
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HilbertThetaSeries.DualIdele.exists_ideal (y : (Af K)ˣ) : ∃ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 ∧
    ∀ w, FractionalIdeal.count K w I = -WithZero.log (Valued.v (pLoc K w (y : Af K))) := by sorry
