-- Prove2me | Theorems.hex_d4.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_wO_stable
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.wO_stable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:15:46.425561+00:00
-- url     : https://prove2.me/theorems/d4d0025d-c4d2-5cb4-bd5e-af2f5b9b61e7
-- title:
--   Col Val S: w O stable
-- statement:
--   The Col Val S construction uses the w O stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L124-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L124-L148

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
variable {K : Type} [Field K] (O : Subring K)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.wO_stable [IsLocalRing O] {n : ℕ} (ν : Fin n → ℕ) (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g.det)
    {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ wO O n ν) : rowAct K (g.map O.subtype) f ∈ wO O n ν := by sorry
