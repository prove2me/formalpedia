-- Prove2me | Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos
-- name    : CartanKillingClosureChevalleyRicci.horner_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:00:51.612985+00:00
-- url     : https://prove2.me/theorems/633e1efb-3416-5208-9074-bc0506228e92
-- title:
--   Horner pos (ARR-2026-1YEPNQ1A288J6A8S)
-- statement:
--   Formalized theorem `CartanKillingClosureChevalleyRicci.horner_pos` from **Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Constant Collapse, and Self-Dual W(F_4) RG-Bridge Optimality** (`ARR-2026-1YEPNQ1A288J6A8S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L48-L51

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.horner_pos {m a b : Int} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    0 < a * m + b := by sorry
