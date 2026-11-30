-- Prove2me | Theorems.hex_7b.hex_50.Thm_RealPinwheel_FiveSixths_covered_fragment_P9_0113
-- name    : RealPinwheel.FiveSixths.covered_fragment_P9_0113
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T05:46:23.116207+00:00
-- url     : https://prove2.me/theorems/7b504550-1b19-4b48-8319-572ce2e5a3d6
-- title:
--   Real-domain coverage fragment F_P9_0113
-- statement:
--   Let $R_\Gamma$ be the real density vectors satisfying this fragment's finite context of strict and non-strict coordinate restrictions, together with the initial ordering, positivity, and density or potential bound. Every such vector belongs to an annotated box of the source certificate family:
--
--   $$R_\Gamma\subseteq\bigcup_{j<N}B_j.$$
--
--   The conclusion is coverage over arbitrary real vectors. The root context has no extra coordinate restrictions and therefore covers the entire density or potential domain. Child contexts partition this domain by exact complementary coordinate inequalities.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family P9; arithmetic validation of a fragment of the real-domain covering proof.

import Definitions.hex_5a.hex_77.Def_RealPinwheel_FiveSixths_LinearFragment
import Definitions.hex_e5.hex_f1.Def_RealPinwheel_FiveSixths_CodeFunctionP9
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.covered_fragment_P9_0113 (d : Fin 9 → ℝ) (hΓ : ∀ a ∈ ((complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 7 60 false)) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 9) 5 68 false)) :: (complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 5 104 false)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 9) 5 52 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 5 26 false) :: (upperAtom (⟨6, by decide⟩ : Fin 9) 1 13 false) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 7 40 false)) :: (complementAtom (upperAtom (⟨7, by decide⟩ : Fin 9) 1 26 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 10 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 4 29 true)) :: (upperAtom (⟨5, by decide⟩ : Fin 9) 7 72 false) :: (upperAtom (⟨7, by decide⟩ : Fin 9) 1 18 false) :: (upperAtom (⟨3, by decide⟩ : Fin 9) 1 9 true) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 3 20 false)) :: (complementAtom (upperAtom (⟨6, by decide⟩ : Fin 9) 1 18 false)) :: (upperAtom (⟨1, by decide⟩ : Fin 9) 4 27 true) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 9) 1 18 false)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 9) 1 14 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 9) 1 13 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 9) 13 138 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 9) 7 68 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 9) 7 34 false) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 9) 11 96 false)) :: initialAtoms 9 8 : List (LinearAtom 9)), a.Holds d) :
    ∃ j : Fin 7968, codeBox (codeFunctionP9 j.val) d := by sorry
