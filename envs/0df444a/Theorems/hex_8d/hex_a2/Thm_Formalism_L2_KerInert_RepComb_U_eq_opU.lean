-- Prove2me | Theorems.hex_8d.hex_a2.Thm_Formalism_L2_KerInert_RepComb_U_eq_opU
-- name    : Formalism.L2.KerInert.RepComb.U_eq_opU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:15.861592+00:00
-- url     : https://prove2.me/theorems/8da2a1d5-7903-5cc0-855e-61e39746c2bd
-- title:
--   Rep Comb: U eq op U
-- statement:
--   The Rep Comb construction uses the U eq op U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepComb.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepComb.lean#L36-L41

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.KerInert.RepComb.U_eq_opU {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ} (t : TaylorLogMetric.VC D a b) (G : TaylorLogMetric.VC D a b → ℂ)
    (z : TaylorLogMetric.VC D a b) : TaylorLogMetric.U D (TaylorLogMetric.tor0 D cc δ) t G z = opU (hK D cc δ a b) t G z := by sorry
