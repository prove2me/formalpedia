-- Prove2me | Theorems.hex_ac.hex_fa.Thm_Sendov_norm_sumEraseProdC_le
-- name    : Sendov.norm_sumEraseProdC_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:56:11.532306+00:00
-- url     : https://prove2.me/theorems/acfa5242-0a1f-4fa9-ac7f-34ee8757d295
-- title:
--   Sendov: norm sum Erase Prod C le
-- statement:
--   A weighted erasure sum with unit-size weights is dominated by the unweighted one.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Analytic/Origin.lean#L260-L273
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Analytic/Origin.lean#L260-L273

import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_91.hex_96.Def_Sendov_Analytic_Maclaurin
import Definitions.hex_e6.hex_02.Def_Sendov_Analytic_Defect
import Definitions.hex_58.hex_af.Def_Sendov_Common_Quadratic
import Definitions.hex_33.hex_80.Def_Sendov_Analytic_Polar
import Definitions.hex_de.hex_6d.Def_Sendov_Analytic_Origin
set_option autoImplicit false
open Sendov

theorem Sendov.norm_sumEraseProdC_le (g f : ℂ → ℂ) : ∀ (s : Multiset ℂ), (∀ v ∈ s, ‖g v‖ ≤ 1) →
    ‖sumEraseProdC s g f‖ ≤ sumEraseProdMap s (fun v => ‖f v‖) := by sorry
