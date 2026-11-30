-- Prove2me | Theorems.hex_53.hex_8f.Thm_Formalism_L2_KerInert_Jet_hur_of_inParam
-- name    : Formalism.L2.KerInert.Jet.hur_of_inParam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:49:35.880281+00:00
-- url     : https://prove2.me/theorems/538f3794-1a6a-5900-81a1-b6c7ffad10e2
-- title:
--   Jet: hur of in Param
-- statement:
--   The Jet construction uses the hur of in Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HurwitzSubstituteTwoSeries.lean#L455-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HurwitzSubstituteTwoSeries.lean#L455-L464

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [Fact p.Prime]
variable (K1 : Type) [Field K1] [Algebra (K0 p) K1] (R1 : Subring K1)
  (hW : ∀ x : WW p, algebraMap (K0 p) K1 (algebraMap (WW p) (K0 p) x) ∈ R1)
include hW

theorem Formalism.L2.KerInert.Jet.hur_of_inParam {ι : Type} [Fintype ι] [DecidableEq ι] {U : MvPowerSeries ι K1}
    (hU : IntR R1 (inParamK p K1 U)) : Hur R1 U := by sorry
