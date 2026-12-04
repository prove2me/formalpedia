-- Prove2me | Theorems.hex_91.hex_7e.Thm_GlobalTheory_SchurExt_continuous_prOf
-- name    : GlobalTheory.SchurExt.continuous_prOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:31:37.966856+00:00
-- url     : https://prove2.me/theorems/917e21d3-cd32-5227-b03d-2fa1da4ce17b
-- title:
--   Schur Ext: continuous pr Of
-- statement:
--   The Schur Ext construction uses the continuous pr Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EventuallyAdelicGLProjectionsFiniteNearOne.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EventuallyAdelicGLProjectionsFiniteNearOne.lean#L55-L56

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

theorem GlobalTheory.SchurExt.continuous_prOf (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℕ) : Continuous (prOf S a) := by sorry
