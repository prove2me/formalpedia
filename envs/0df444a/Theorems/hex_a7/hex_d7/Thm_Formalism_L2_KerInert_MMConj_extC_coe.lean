-- Prove2me | Theorems.hex_a7.hex_d7.Thm_Formalism_L2_KerInert_MMConj_extC_coe
-- name    : Formalism.L2.KerInert.MMConj.extC_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:13:45.158282+00:00
-- url     : https://prove2.me/theorems/a7d72b88-0f48-539e-b929-7db201096da1
-- title:
--   MMConj: ext C coe
-- statement:
--   The MMConj construction uses the ext C coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/MMConj.lean#L68-L70

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.KerInert.MMConj

theorem Formalism.L2.KerInert.MMConj.extC_coe {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    extC τ (x : ℂ_[p]) = ((τ x : PadicAlgCl p) : ℂ_[p]) := by sorry
