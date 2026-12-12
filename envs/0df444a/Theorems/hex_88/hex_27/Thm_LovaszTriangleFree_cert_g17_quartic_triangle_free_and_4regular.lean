-- Prove2me | Theorems.hex_88.hex_27.Thm_LovaszTriangleFree_cert_g17_quartic_triangle_free_and_4regular
-- name    : LovaszTriangleFree.cert_g17_quartic_triangle_free_and_4regular
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:40:45.339034+00:00
-- url     : https://prove2.me/theorems/8827de58-93ba-5cb7-962d-6817dcbf9e83
-- title:
--   Cert g17 quartic triangle free and 4regular: T15: Kernel-`decide` certificate that G_17^(4) = Cay(F_17, H_4) is loopless, symmetric,
-- statement:
--   T15: Kernel-`decide` certificate that G_17^(4) = Cay(F_17, H_4) is loopless, symmetric,
--       4-regular, and strictly triangle-free.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.cert_g17_quartic_triangle_free_and_4regular` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L405-L409

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.cert_g17_quartic_triangle_free_and_4regular :
    checkCirculantTF 17 4 H4_17 = true := by sorry
