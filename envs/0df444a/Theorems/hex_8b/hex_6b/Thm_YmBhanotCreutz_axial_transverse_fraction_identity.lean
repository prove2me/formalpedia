-- Prove2me | Theorems.hex_8b.hex_6b.Thm_YmBhanotCreutz_axial_transverse_fraction_identity
-- name    : YmBhanotCreutz.axial_transverse_fraction_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:41:35.756624+00:00
-- url     : https://prove2.me/theorems/8b6b8380-1e73-5661-8308-238aeffedf21
-- title:
--   Axial transverse fraction identity (ARR-2026-2REP33AHMC8FMVFC)
-- statement:
--   Formalized theorem `YmBhanotCreutz.axial_transverse_fraction_identity` from **Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-Adjoint (Bhanot-Creutz) Lattice Yang-Mills Theory** (`ARR-2026-2REP33AHMC8FMVFC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BhanotCreutzCerts.lean` (`ARR-2026-2REP33AHMC8FMVFC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-A", AIRR.SCIENCE record ARR-2026-2REP33AHMC8FMVFC, https://airr.science/papers/ARR-2026-2REP33AHMC8FMVFC/ (DOI: 10.5281/zenodo.24653402) — src/lean/BhanotCreutzCerts.lean#L113-L115

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem YmBhanotCreutz.axial_transverse_fraction_identity (n : Nat) :
    2 * (n + 1) + n * (n + 1) = (n + 2) * (n + 1) := by sorry
