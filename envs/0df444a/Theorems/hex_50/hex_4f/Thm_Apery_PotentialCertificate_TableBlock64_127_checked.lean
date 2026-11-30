-- Prove2me | Theorems.hex_50.hex_4f.Thm_Apery_PotentialCertificate_TableBlock64_127_checked
-- name    : Apery.PotentialCertificate.TableBlock64_127.checked
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-13T15:09:47.955647+00:00
-- url     : https://prove2.me/theorems/504f9354-2415-4e32-bf9c-ffb78d9ba718
-- title:
--   Checked potential-table certificates, intervals 64–127
-- statement:
--   Let $C_{64,127}$ be the stored rational certificate tree for intervals 64 through 127 of the 684-cell potential table. Every check in its validity predicate succeeds:
--
--   $$\operatorname{Valid}(C_{64,127}).$$
--
--   This includes the domain and series inequalities for the logarithm and arctangent bounds, the square-root enclosures, the sixteen weighted potential components, the interval-domain conditions, and overlap at every internal join. Each row's rational upper and lower bounds also satisfy
--
--   $$2u-v\le -\frac{1329}{200}.$$
--
--   The theorem is an arithmetic certificate; the generic soundness theorem supplies its real-analytic interpretation.
-- source:
--   Derived rational-certificate encoding of mo271/Zeta5 at commit 7fe736760f4b96bfdb4334b68e3b3124ecbe10b0, Apery/Table2/All.lean, potential_ineq_le_two (lines 4116–4120), and the U*.lean/I*.lean certificate files; https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Table2/All.lean#L4116-L4120. The certificate datatype and its generic soundness adapter are new formalization infrastructure.

import Definitions.hex_8b.hex_11.Def_Zeta5_PotentialTableBlock64_127Data

theorem Apery.PotentialCertificate.TableBlock64_127.checked : Apery.PotentialCertificate.TableBlock64_127.certificate.Valid := by sorry
