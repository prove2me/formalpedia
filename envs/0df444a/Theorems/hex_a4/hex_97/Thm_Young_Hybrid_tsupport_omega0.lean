-- Prove2me | Theorems.hex_a4.hex_97.Thm_Young_Hybrid_tsupport_omega0
-- name    : Young.Hybrid.tsupport_omega0
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:32.023641+00:00
-- url     : https://prove2.me/theorems/a497c6e2-fb42-5c26-b724-5d018f58b59c
-- title:
--   Lemma tsupport_omega0 (module DyadicPartition)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem tsupport_omega0 : tsupport omega0 ⊆ Set.Icc (1 / 2) 2
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_family_kernel_bound`, `Young.Hybrid.kernel_eq_fSep`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DyadicPartition`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DyadicPartition.lean#L45-L48

import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.tsupport_omega0 : tsupport omega0 ⊆ Set.Icc (1 / 2) 2 := by sorry
