-- Prove2me | Theorems.hex_87.hex_68.Thm_MitoAtpModulationCert_active_coherent_ratchet_dual_floor
-- name    : MitoAtpModulationCert.active_coherent_ratchet_dual_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:57:22.489266+00:00
-- url     : https://prove2.me/theorems/876805c2-2573-5723-9245-3f01e60f764e
-- title:
--   Active coherent ratchet dual floor
-- statement:
--   Theorem 15: Exact Additive Active Coherent Ratchet Power Conservation Floor: Under First-Law power balance P_maint + P_atp + P_loss = P_in with P_maint, P_atp, P_loss >= 0, total input power must clear the exact additive sum P_maint + P_atp <= P_in (no factor-2 slack).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MitoAtpModulationCert.active_coherent_ratchet_dual_floor` from `src/lean/MitoAtpModulationCert.lean` (`ARR-2026-0CXEJ0MRT995CAK8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Thermodynamic Bounds on Infrared-Modulated ATP Synthesis: Separating Photothermal Heating, Passive Polaritonic Catalysis, and Coherent Ratchets at 71 THz", AIRR.SCIENCE record ARR-2026-0CXEJ0MRT995CAK8, https://airr.science/papers/ARR-2026-0CXEJ0MRT995CAK8/ (DOI: 10.5281/zenodo.24646488) — src/lean/MitoAtpModulationCert.lean#L181-L185

theorem MitoAtpModulationCert.active_coherent_ratchet_dual_floor (P_in P_maint P_atp P_loss : Int)
    (hM : 0 <= P_maint) (hA : 0 <= P_atp) (hL : 0 <= P_loss)
    (hBal : P_maint + P_atp + P_loss = P_in) :
    P_maint <= P_in /\ P_atp <= P_in /\ P_maint + P_atp <= P_in := by sorry
