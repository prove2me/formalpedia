-- Prove2me | Theorems.hex_ac.hex_6a.Thm_DistanceLaplacianSNFCore_balanced_dq_h_div_a
-- name    : DistanceLaplacianSNFCore.balanced_dq_h_div_a
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:05.478068+00:00
-- url     : https://prove2.me/theorems/ac6a703d-8ce7-56cf-9c18-657df9a464da
-- title:
--   Balanced dq h div a: For D^Q(K_{m^k}), h = gcd(4, k+1) divides a = (k+1)*m - 4 whenever (k+1)*m >= 4
-- statement:
--   For D^Q(K_{m^k}), h = gcd(4, k+1) divides a = (k+1)*m - 4 whenever (k+1)*m >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.balanced_dq_h_div_a` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L87-L93

theorem DistanceLaplacianSNFCore.balanced_dq_h_div_a (k m : Nat) :
    Nat.gcd 4 (k + 1) ∣ (k + 1) * m - 4 := by sorry
