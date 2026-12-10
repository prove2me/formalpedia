-- Prove2me | Theorems.hex_68.hex_b0.Thm_YmBhanotCreutz_two_mul_triSum
-- name    : YmBhanotCreutz.two_mul_triSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:41:53.695851+00:00
-- url     : https://prove2.me/theorems/68b01e86-73d4-59e6-a163-242e27598850
-- title:
--   Two mul tri Sum (ARR-2026-2REP33AHMC8FMVFC)
-- statement:
--   Formalized theorem `YmBhanotCreutz.two_mul_triSum` from **Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-Adjoint (Bhanot-Creutz) Lattice Yang-Mills Theory** (`ARR-2026-2REP33AHMC8FMVFC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BhanotCreutzCerts.lean` (`ARR-2026-2REP33AHMC8FMVFC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-A", AIRR.SCIENCE record ARR-2026-2REP33AHMC8FMVFC, https://airr.science/papers/ARR-2026-2REP33AHMC8FMVFC/ (DOI: 10.5281/zenodo.24653402) — src/lean/BhanotCreutzCerts.lean#L105-L111

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem YmBhanotCreutz.two_mul_triSum (n : Nat) : 2 * triSum n = (n + 1) * n := by sorry
