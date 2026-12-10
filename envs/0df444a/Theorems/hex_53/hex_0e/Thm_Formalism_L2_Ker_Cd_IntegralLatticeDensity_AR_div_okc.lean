-- Prove2me | Theorems.hex_53.hex_0e.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_AR_div_okc
-- name    : Formalism.L2.Ker.Cd.IntegralLatticeDensity.AR.div_okc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:58:28.002579+00:00
-- url     : https://prove2.me/theorems/530eada5-6aa5-5a4c-8bbe-8a8391b3b231
-- title:
--   AR: div okc
-- statement:
--   The AR construction uses the div okc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/HfArith.lean#L333-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/HfArith.lean#L333-L401

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_aa.hex_d2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HfTrace
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_4b.hex_f8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterion
import Definitions.hex_87.hex_fe.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_HfArith
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.AR
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.Ker.Cd.IntegralLatticeDensity.IO
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable (D : Car)

theorem Formalism.L2.Ker.Cd.IntegralLatticeDensity.AR.div_okc (cc : Ideal (𝓞 D.host.K)) (hcc : cc ≠ ⊥) (δ : ℂ) (hδ : δ ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ area (lamOf D cc δ) = Complex.normSq δ * (Real.sqrt D.host.d / 2) * m ∧
      ∀ c ∈ cc, ∀ c' ∈ cc, OKc D (starRingEnd ℂ (ph D c') * ph D c / m) := by sorry
