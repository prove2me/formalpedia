-- Prove2me | Theorems.hex_ca.hex_16.Thm_YmBhanotCreutz_mul_assoc_pure
-- name    : YmBhanotCreutz.mul_assoc_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:41:47.087865+00:00
-- url     : https://prove2.me/theorems/ca16f97a-9855-5357-8e49-8dd9616a34c5
-- title:
--   Mul assoc pure (ARR-2026-2REP33AHMC8FMVFC)
-- statement:
--   Formalized theorem `YmBhanotCreutz.mul_assoc_pure` from **Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-Adjoint (Bhanot-Creutz) Lattice Yang-Mills Theory** (`ARR-2026-2REP33AHMC8FMVFC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BhanotCreutzCerts.lean` (`ARR-2026-2REP33AHMC8FMVFC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-A", AIRR.SCIENCE record ARR-2026-2REP33AHMC8FMVFC, https://airr.science/papers/ARR-2026-2REP33AHMC8FMVFC/ (DOI: 10.5281/zenodo.24653402) — src/lean/BhanotCreutzCerts.lean#L78-L83

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem YmBhanotCreutz.mul_assoc_pure (a b c : Nat) : (a * b) * c = a * (b * c) := by sorry
