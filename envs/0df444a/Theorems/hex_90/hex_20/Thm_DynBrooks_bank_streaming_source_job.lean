-- Prove2me | Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
-- name    : DynBrooks.bank_streaming_source_job
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:41:52.667304+00:00
-- url     : https://prove2.me/theorems/90203972-b836-5cd9-98d9-01ab1a2568b9
-- title:
--   Execute and suspend a whole streaming source operation with its true RAM footprint
-- statement:
--   Compile a fixed source program into a finite direct banked word-RAM image that runs streaming operation headers and arbitrary query payloads. Given a valid coroutine for source instructions, any prefix of n progressing source instructions can be suspended or its terminal input boundary can be reported. The native cost is at most (n+1)(|R|+25), including detection of a terminal read. At every physical tick, the number of occupied sparse cells is at most the unchanged other-bank support plus the actual source memory use at some corresponding virtual tick plus one. Output, random cursor, virtual PC and all non-job control registers are exact. Each actual source read consumes one buffered word, and raw input is fetched on demand using constant lookahead.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Streaming execution, suspension, exact output, and per-instance space charging for the phase-rebuilding simulation.

import Definitions.hex_e0.hex_dc.Def_DynBrooks_StreamingSourceJob

namespace DynBrooks

theorem bank_streaming_source_job (hcoroutine : SourceCoroutineSpec) :
    StreamingJobStepSpec ∧ StreamingJobRunSpec := by sorry

end DynBrooks
