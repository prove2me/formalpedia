-- Prove2me | Theorems.hex_d0.hex_55.Thm_Formalism_L2_Pj_GenericSectionMinimum_isIntegral_xr
-- name    : Formalism.L2.Pj.GenericSectionMinimum.isIntegral_xr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:01.348585+00:00
-- url     : https://prove2.me/theorems/d0550ffd-d26f-559c-83e6-1ef493bedbcf
-- title:
--   Generic Section Minimum: is Integral xr
-- statement:
--   The Generic Section Minimum construction uses the is Integral xr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenericSectionMinimumIntegral.lean#L49-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/GenericSectionMinimumIntegral.lean#L49-L271

import Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
import Definitions.hex_f0.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_TotalDegreePderivLt
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenericSectionMinimumIntegral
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
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain IsLocalRing
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.L2.Pj.GenericSectionMinimum.isIntegral_xr (hfd : FiniteDimensional (Kp X la N) (OsK X la w)) (k : Fin N) :
    IsIntegral (Op X la N) (toOsK X la w (xr X la w k)) := by sorry
