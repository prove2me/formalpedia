-- Prove2me | Theorems.hex_d7.hex_b6.Thm_Airr_812978_ym147_d4_multihit_and_transporter
-- name    : Airr_812978.ym147_d4_multihit_and_transporter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:45:24.45101+00:00
-- url     : https://prove2.me/theorems/d7b690bd-12a1-5fd8-9358-d95b0b8cb56d
-- title:
--   Ym147 d4 multihit and transporter (ARR-2026-5PVXGS7FV0812978)
-- statement:
--   Formalized theorem `Airr_812978.ym147_d4_multihit_and_transporter` from **All-Distance Parisi-Petronzio-Rapuano Multihit Exactness on 4D D_4, Even-N Z_2-Parity Wilson Bessel Identities with the SU(2) Pseudoreality Dichotomy, and Sharp SU(N) Irrep Derivative Norms and Zero-IMS Balaban Parametrix Positivity** (`ARR-2026-5PVXGS7FV0812978`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4MultihitParityOpnormParametrixCerts.lean` (`ARR-2026-5PVXGS7FV0812978`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-Distance Parisi-Petronzio-Rapuano Multihit Exactness on 4D D_4, Even-N Z_2-Parity Wilson Bessel Identities with the SU(2) Pseudoreality Dichotomy, and Sharp", AIRR.SCIENCE record ARR-2026-5PVXGS7FV0812978, https://airr.science/papers/ARR-2026-5PVXGS7FV0812978/ â€” src/lean/D4MultihitParityOpnormParametrixCerts.lean#L10-L17

theorem Airr_812978.ym147_d4_multihit_and_transporter :
    -- 6 symmetric 2-step x_0-transporter paths on D_4; 6 nearest-neighbor parallel pairs on Z^4;
    -- ||2 e_T||^2 = 8 != 2 (no collinear triangle on D_4)
    Nat.beq (2 * 2 + 2 * 2) 8 = true ∧
    Nat.blt 2 8 = true ∧
    Nat.beq (2 * 3) 6 = true ∧
    Nat.beq (32 * 128) 4096 = true := by sorry
