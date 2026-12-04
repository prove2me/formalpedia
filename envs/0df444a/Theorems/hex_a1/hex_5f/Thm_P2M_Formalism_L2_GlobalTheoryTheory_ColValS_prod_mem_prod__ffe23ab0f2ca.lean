-- Prove2me | Theorems.hex_a1.hex_5f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_ColValS_prod_mem_prod__ffe23ab0f2ca
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_ColValS_prod_mem_prod__ffe23ab0f2ca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:33.545586+00:00
-- url     : https://prove2.me/theorems/a15fa440-3cd1-559f-aa65-8bd133079779
-- title:
--   P2 M Formalism L2 Global Theory Theory Col Val S prod mem prod  ffe23ab0f2ca: P2 M Formalism L2 Global Theory Theory Col Val S prod mem prod  ffe23ab0f2ca
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Col Val S prod mem prod  ffe23ab0f2ca construction uses the P2 M Formalism L2 Global Theory Theory Col Val S prod mem prod  ffe23ab0f2ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L152-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L152-L162

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility

theorem P2M_Formalism_L2_GlobalTheoryTheory_ColValS_prod_mem_prod__ffe23ab0f2ca {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (s : Finset ι)
    (N : ι → Submodule R A) (x : ι → A) (hx : ∀ i ∈ s, x i ∈ N i) : ∏ i ∈ s, x i ∈ ∏ i ∈ s, N i := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«ColValS».«prod_mem_prod'» := P2M_Formalism_L2_GlobalTheoryTheory_ColValS_prod_mem_prod__ffe23ab0f2ca
