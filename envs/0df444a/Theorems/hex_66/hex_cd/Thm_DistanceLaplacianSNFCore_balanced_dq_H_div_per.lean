-- Prove2me | Theorems.hex_66.hex_cd.Thm_DistanceLaplacianSNFCore_balanced_dq_H_div_per
-- name    : DistanceLaplacianSNFCore.balanced_dq_H_div_per
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:11.435319+00:00
-- url     : https://prove2.me/theorems/66cd84e6-e7ab-5586-a7e3-b13729c1480a
-- title:
--   Balanced dq H div per: For D^Q(K_{m^k}), H = gcd(4, (k+1)*m) divides 2 * ((k+1)*m - 2) whenever (k+1)*m >= 2
-- statement:
--   For D^Q(K_{m^k}), H = gcd(4, (k+1)*m) divides 2 * ((k+1)*m - 2) whenever (k+1)*m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.balanced_dq_H_div_per` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L95-L103

theorem DistanceLaplacianSNFCore.balanced_dq_H_div_per (k m : Nat) (hge : 2 <= (k + 1) * m) :
    Nat.gcd 4 ((k + 1) * m) ∣ 2 * ((k + 1) * m - 2) := by sorry
