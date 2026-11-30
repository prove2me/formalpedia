-- Prove2me | Theorems.hex_4b.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_cT_eq_conjTranspose
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cT_eq_conjTranspose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:45.688155+00:00
-- url     : https://prove2.me/theorems/4b9c6040-0f5b-5adc-89ed-c42e957f2038
-- title:
--   Trace Integrality: c T eq conj Transpose
-- statement:
--   The Trace Integrality construction uses the c T eq conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L39-L41

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cT_eq_conjTranspose {m p : Type} (M : Matrix m p ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by sorry
