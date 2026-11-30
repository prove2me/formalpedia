-- Prove2me | Theorems.hex_83.hex_5e.Thm_DeletionCode_TraceSpectrumAssembly_spectrum_sum_apply
-- name    : DeletionCode.TraceSpectrumAssembly.spectrum_sum_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:49:13.328549+00:00
-- url     : https://prove2.me/theorems/835ea7a6-0c24-4319-89e7-22195ba8567c
-- title:
--   Trace Spectrum Assembly: spectrum sum apply
-- statement:
--   The full trace's spectrum difference is the sum of isolated edit
--   differences, indexed by its actual deletion and insertion columns.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/TraceSpectrumAssembly.lean#L105-L131
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/TraceSpectrumAssembly.lean#L105-L131

import Definitions.hex_a1.hex_ca.Def_DeletionCode_TraceEditData
import Definitions.hex_4d.hex_05.Def_DeletionCode_TraceMatchedSuffix
import Definitions.hex_6a.hex_d8.Def_DeletionCode_SpectrumPrefixChange
import Definitions.hex_db.hex_84.Def_DeletionCode_TraceSpectrumAssembly
set_option autoImplicit true
open DeletionCode DeletionCode.TraceSpectrumAssembly
open AlignmentTrace FiniteConflictGraph TraceEditData SignedSupport
open SpectrumPrefixChange TraceMatchedSuffix
open scoped BigOperators

theorem DeletionCode.TraceSpectrumAssembly.spectrum_sum_apply {trace : Trace} {L : ℕ} (hL : 1 ≤ L)
    (hsep : Separated (4 * L) trace) (g : Gram L) :
    spectrum trace.target L g - spectrum trace.source L g =
      ∑ c : EditColumn trace,
        (spectrum (oneEditTarget trace c) L g - spectrum trace.source L g) := by sorry
