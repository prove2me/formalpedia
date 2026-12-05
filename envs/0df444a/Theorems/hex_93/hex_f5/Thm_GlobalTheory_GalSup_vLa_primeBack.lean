-- Prove2me | Theorems.hex_93.hex_f5.Thm_GlobalTheory_GalSup_vLa_primeBack
-- name    : GlobalTheory.GalSup.vLa_primeBack
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:22.084459+00:00
-- url     : https://prove2.me/theorems/93f5efb1-b77d-5a2d-898a-0af92f3869d5
-- title:
--   Gal Sup: v La prime Back
-- statement:
--   The Gal Sup construction uses the v La prime Back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntValuationPrimeBack.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntValuationPrimeBack.lean#L66-L68

import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RuleBaseChangeSectionValuesSemilinear
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_ee.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntValuationPrimeBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
open IsDedekindDomain
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GalSup
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.GalSup.vLa_primeBack (s : K ≃+* K) (la : HeightOneSpectrum (𝓞 K)) (x : K) :
    vLa (primeBack s la) x = vLa la (s x) := by sorry
