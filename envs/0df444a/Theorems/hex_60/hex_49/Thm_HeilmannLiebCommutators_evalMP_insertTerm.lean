-- Prove2me | Theorems.hex_60.hex_49.Thm_HeilmannLiebCommutators_evalMP_insertTerm
-- name    : HeilmannLiebCommutators.evalMP_insertTerm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:04:08.037838+00:00
-- url     : https://prove2.me/theorems/6049b3d6-318c-5044-b534-ca36426a0796
-- title:
--   Eval MP insert Term (ARR-2026-5PE27FMFNK991A0V)
-- statement:
--   Formalized theorem `HeilmannLiebCommutators.evalMP_insertTerm` from **Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of Finite Free Commutator Real-Rootedness up to Dimension Six** (`ARR-2026-5PE27FMFNK991A0V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeilmannLiebCommutators.lean` (`ARR-2026-5PE27FMFNK991A0V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Heilmann-Lieb Matching Factorization, Orthogonal-Unitary Euler-Rolle Interlacing, and Complete Resolution of Finite Free Commutator Real-Rootedness up", AIRR.SCIENCE record ARR-2026-5PE27FMFNK991A0V, https://airr.science/papers/ARR-2026-5PE27FMFNK991A0V/ — src/lean/HeilmannLiebCommutators.lean#L690-L727

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V

open HeilmannLiebCommutators

theorem HeilmannLiebCommutators.evalMP_insertTerm (env : Nat → Int) (c : Int) (m : List Nat) (p : List (Int × List Nat)) :
    evalMP env (insertTerm c m p) = c * evalMon env m + evalMP env p := by sorry
