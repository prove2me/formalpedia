-- Prove2me | Theorems.hex_4a.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_ten_mem
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.ten_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:14:50.523271+00:00
-- url     : https://prove2.me/theorems/4a4a9eaf-8d1c-553e-8aab-97237e6aa608
-- title:
--   Col Val S: ten mem
-- statement:
--   The Col Val S construction uses the ten mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L197-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean#L197-L238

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
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (w : Pl.Pl) {n : ℕ}
  (lam : Tau → DomWeight n)

theorem Formalism.L2.GlobalTheoryTheory.ColValS.ten_mem {F : Tau → MvPolynomial (Fin n × Fin n) LL}
    (hF : ∀ τ, F τ ∈ wO (intW Pl w) n (lam τ).natW) : Formalism.MainNotions.flipTwoThree.ten F ∈ isO Pl w lam := by sorry
