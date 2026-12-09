-- Prove2me | Theorems.hex_c1.hex_0b.Thm_DistanceLaplacianSNFCore_split_dl_mult_sum
-- name    : DistanceLaplacianSNFCore.split_dl_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:48:29.196227+00:00
-- url     : https://prove2.me/theorems/c10b90db-da37-58c4-8505-115d0be80032
-- title:
--   Split dl mult sum: Total invariant-factor multiplicity count for D^L(K_a v E_b) when a >= 2, b >= 2:
-- statement:
--   Total invariant-factor multiplicity count for D^L(K_a v E_b) when a >= 2, b >= 2:
--       2 units + r copies of g + (M - r) copies of u + r copies of lcm + 1 top + 1 zero = a + b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.split_dl_mult_sum` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L45-L50

theorem DistanceLaplacianSNFCore.split_dl_mult_sum (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    2 + min (a - 2) (b - 2) + (max (a - 2) (b - 2) - min (a - 2) (b - 2))
      + min (a - 2) (b - 2) + 1 + 1 = a + b := by sorry
