-- Prove2me | Theorems.hex_a3.hex_7d.Thm_ChamberDagSignCore_sign_flip_involution_and_injective
-- name    : ChamberDagSignCore.sign_flip_involution_and_injective
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:50:50.029476+00:00
-- url     : https://prove2.me/theorems/a37d6d58-855c-5e08-9720-1d1ed52f41b4
-- title:
--   Sign flip involution and injective: Theorem 2 (Universal Sign-Flip Involution & Distinctness for Non-Empty Masks):
-- statement:
--   Theorem 2 (Universal Sign-Flip Involution & Distinctness for Non-Empty Masks):
--       For ANY dimension m, ANY nonzero sign vector s (s i != 0 for all i), and ANY mask M:
--         (a) flipping twice by M restores s identically (flipSigns (flipSigns s M) M = s);
--         (b) if M is non-empty (exists i, M i = true), then flipSigns s M != s;
--         (c) distinct masks M1 != M2 produce distinct target sign vectors flipSigns s M1 != flipSigns s M2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ChamberDagSignCore.sign_flip_involution_and_injective` from `lean/ChamberDagSignCore.lean` (`ARR-2026-422KRPSP0Q96DTVT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs", AIRR.SCIENCE record ARR-2026-422KRPSP0Q96DTVT, https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/ (DOI: 10.5281/zenodo.24646515) â€” lean/ChamberDagSignCore.lean#L71-L99

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem ChamberDagSignCore.sign_flip_involution_and_injective {m : Nat} (s : Fin m → Int)
    (hnz : ∀ i : Fin m, s i ≠ 0) :
    (∀ M i, flipSigns (flipSigns s M) M i = s i) ∧
    (∀ M, (∃ i, M i = true) → flipSigns s M ≠ s) ∧
    (∀ M1 M2, flipSigns s M1 = flipSigns s M2 → M1 = M2) := by sorry
