-- Prove2me | Theorems.hex_51.hex_ea.Thm_Formalism_L2_KerInert_IntTens_analyticAt_finprod
-- name    : Formalism.L2.KerInert.IntTens.analyticAt_finprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:36:57.693578+00:00
-- url     : https://prove2.me/theorems/51ea4de8-1386-5f29-beb8-34eb4f9b0fe2
-- title:
--   Int Tens: analytic At finprod
-- statement:
--   The Int Tens construction uses the analytic At finprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntTens.lean#L489-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntTens.lean#L489-L497

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_5d.hex_dc.Thm_Formalism_L2_Th1_H_taylorMvComp
import Theorems.hex_15.hex_91.Thm_Formalism_L2_Th1_H_taylorMvMul
import Theorems.hex_c9.hex_ca.Thm_Formalism_L2_Th1_H_taylorMv_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open Formalism.L2.Th1.H (taylorMv linSubst taylorMvMul taylorMvComp taylorMv_coeff)
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.L2.KerInert.IntTens.analyticAt_finprod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {ι : Type*} (s : Finset ι)
    (H : ι → E → ℂ) (hH : ∀ i, AnalyticAt ℂ (H i) x) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, H i w) x := by sorry
