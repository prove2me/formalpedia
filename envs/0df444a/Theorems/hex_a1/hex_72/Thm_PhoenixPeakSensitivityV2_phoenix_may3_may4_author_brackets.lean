-- Prove2me | Theorems.hex_a1.hex_72.Thm_PhoenixPeakSensitivityV2_phoenix_may3_may4_author_brackets
-- name    : PhoenixPeakSensitivityV2.phoenix_may3_may4_author_brackets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:14.317501+00:00
-- url     : https://prove2.me/theorems/a1726345-d8dd-58c0-8107-a36a5736bf75
-- title:
--   Phoenix may3 may4 author brackets: Theorem 15 (Exact Rational Brackets for May 3, May 4, Author Grid & Direct Ratios — Zero Axioms):
-- statement:
--   Theorem 15 (Exact Rational Brackets for May 3, May 4, Author Grid & Direct Ratios — Zero Axioms):
--       Certifies exact 4-decimal brackets for all primary Phoenix coincidence ratios.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.phoenix_may3_may4_author_brackets` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L486-L497

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.phoenix_may3_may4_author_brackets :
    qLt ⟨7583, 10000, by decide⟩ qRatioHE17S ∧ qLt qRatioHE17S ⟨7584, 10000, by decide⟩ ∧
    qLt ⟨7534, 10000, by decide⟩ qRatioHE17E ∧ qLt qRatioHE17E ⟨7535, 10000, by decide⟩ ∧
    qLt ⟨9898, 10000, by decide⟩ qRatioHE16S ∧ qLt qRatioHE16S ⟨9899, 10000, by decide⟩ ∧
    qLt ⟨9896, 10000, by decide⟩ qRatioHE16E ∧ qLt qRatioHE16E ⟨9897, 10000, by decide⟩ ∧
    qLt ⟨6874, 10000, by decide⟩ qRatioHE18S ∧ qLt qRatioHE18S ⟨6875, 10000, by decide⟩ ∧
    qLt ⟨7660, 10000, by decide⟩ qDirectStart ∧ qLt qDirectStart ⟨7661, 10000, by decide⟩ ∧
    qLt ⟨7612, 10000, by decide⟩ qDirectEnd ∧ qLt qDirectEnd ⟨7613, 10000, by decide⟩ := by sorry
