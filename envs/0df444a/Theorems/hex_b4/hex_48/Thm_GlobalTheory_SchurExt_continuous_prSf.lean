-- Prove2me | Theorems.hex_b4.hex_48.Thm_GlobalTheory_SchurExt_continuous_prSf
-- name    : GlobalTheory.SchurExt.continuous_prSf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:31:22.557329+00:00
-- url     : https://prove2.me/theorems/b44821fd-b5fc-575e-9d20-f6273bf914b8
-- title:
--   Schur Ext: continuous pr Sf
-- statement:
--   The Schur Ext construction uses the continuous pr Sf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EventuallyAdelicGLProjectionsFiniteNearOne.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EventuallyAdelicGLProjectionsFiniteNearOne.lean#L52-L53

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_9c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyAdelicGLProjectionsFiniteNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.SchurExt.continuous_prSf (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℕ) : Continuous (prSf S a) := by sorry
