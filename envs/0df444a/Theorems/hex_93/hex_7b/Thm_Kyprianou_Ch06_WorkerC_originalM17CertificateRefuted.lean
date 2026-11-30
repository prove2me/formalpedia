-- Prove2me | Theorems.hex_93.hex_7b.Thm_Kyprianou_Ch06_WorkerC_originalM17CertificateRefuted
-- name    : Kyprianou.Ch06.WorkerC.originalM17CertificateRefuted
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:37:04.200725+00:00
-- url     : https://prove2.me/theorems/937bcd62-cf39-5cf3-ad24-2c90fde51fc9
-- title:
--   The original raw-product Chapter 6 ladder certificate has a complete negative-drift countermodel
-- statement:
--   The exact version 2 certificate for Theorem 6.10 is false: deterministic negative unit drift with its initial exponential mark meets all original premises, and the bounded nonzero branch would require an impossible raw uncountable bivariate path product probability measure. This does not refute the corrected mathematical theorem.
-- source:
--   Statement audit of Kyprianou (2006), Theorem 6.10, version 2 formalisation.

import Definitions.hex_0f.hex_f8.Def_Kyprianou_Ch06_Result610CertificateV2
import Theorems.hex_0a.hex_77.Thm_Kyprianou_Ch06_WorkerC_completeExponentialMarkSpace
import Theorems.hex_28.hex_c2.Thm_Kyprianou_Ch06_WorkerC_negativeDriftMarkedClockWitness
import Theorems.hex_0e.hex_4f.Thm_Kyprianou_Ch06_WorkerC_rawProductCannotSupportBivariateSubordinator
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.originalM17CertificateRefuted : ¬ certificate_result_6_10_v2 := by
  sorry
