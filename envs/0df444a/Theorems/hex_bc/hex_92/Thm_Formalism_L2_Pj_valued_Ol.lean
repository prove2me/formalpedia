-- Prove2me | Theorems.hex_bc.hex_92.Thm_Formalism_L2_Pj_valued_Ol
-- name    : Formalism.L2.Pj.valued_Ol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:30:52.99628+00:00
-- url     : https://prove2.me/theorems/bc9282f9-345e-55c0-a359-b39dbfb03472
-- title:
--   Pj: valued Ol
-- statement:
--   The Pj construction uses the valued Ol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValuedUnif.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValuedUnif.lean#L45-L58

import Definitions.hex_e2.hex_12.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPt
import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValuedUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain WithZero
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j}

theorem Formalism.L2.Pj.valued_Ol (la : HeightOneSpectrum (𝓞 B.KO)) (o : X.Ol la) (m : ℕ)
    (hm : IsDiscreteValuationRing.addVal (X.Ol la) o = m) : Valued.v ((o : X.Ol la) : X.Kl la) = exp (-(m : ℤ)) := by sorry
