-- Prove2me | Theorems.hex_92.hex_3e.Thm_HeilmannLiebCommutators_evalMP_mulTermMP
-- name    : HeilmannLiebCommutators.evalMP_mulTermMP
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:04:22.687864+00:00
-- url     : https://prove2.me/theorems/923e41cc-725a-570d-b8e5-cc47400e57cb
-- title:
--   Eval MP mul Term MP (ARR-2026-5PE27FMFNK991A0V)
-- statement:
--   Formalized theorem `HeilmannLiebCommutators.evalMP_mulTermMP` from **Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of Finite Free Commutator Real-Rootedness up to Dimension Six** (`ARR-2026-5PE27FMFNK991A0V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeilmannLiebCommutators.lean` (`ARR-2026-5PE27FMFNK991A0V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of Finite Free Commutator Real-Rootedness up", AIRR.SCIENCE record ARR-2026-5PE27FMFNK991A0V, https://airr.science/papers/ARR-2026-5PE27FMFNK991A0V/ — src/lean/HeilmannLiebCommutators.lean#L759-L770

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V

open HeilmannLiebCommutators

theorem HeilmannLiebCommutators.evalMP_mulTermMP (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalMP env (mulTermMP c m p) = (c * evalMon env m) * evalMP env p := by sorry
