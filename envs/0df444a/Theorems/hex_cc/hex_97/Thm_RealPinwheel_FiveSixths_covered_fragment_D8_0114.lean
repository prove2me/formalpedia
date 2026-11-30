-- Prove2me | Theorems.hex_cc.hex_97.Thm_RealPinwheel_FiveSixths_covered_fragment_D8_0114
-- name    : RealPinwheel.FiveSixths.covered_fragment_D8_0114
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T07:59:11.631194+00:00
-- url     : https://prove2.me/theorems/cc97abdf-a45f-4078-a719-03f0ddf3cafa
-- title:
--   Real-domain coverage fragment F_D8_0114
-- statement:
--   Let $R_\Gamma$ be the real density vectors satisfying this fragment's finite context of strict and non-strict coordinate restrictions, together with the initial ordering, positivity, and density or potential bound. Every such vector belongs to an annotated box of the source certificate family:
--
--    $$R_\Gamma\subseteq\bigcup_{j<N}B_j.$$
--
--    The conclusion is coverage over arbitrary real vectors. The root context has no extra coordinate restrictions and therefore covers the entire density or potential domain. Child contexts partition this domain by exact complementary coordinate inequalities.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family D8; arithmetic validation of a fragment of the real-domain covering proof.

import Definitions.hex_5a.hex_77.Def_RealPinwheel_FiveSixths_LinearFragment
import Definitions.hex_7f.hex_1d.Def_RealPinwheel_FiveSixths_CodeFunctionD8
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.covered_fragment_D8_0114 (d : Fin 8 → ℝ) (hΓ : ∀ a ∈ ((complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 5 18 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 2 17 false)) :: (upperAtom (⟨3, by decide⟩ : Fin 8) 1 9 true) :: (upperAtom (⟨5, by decide⟩ : Fin 8) 1 17 false) :: (upperAtom (⟨6, by decide⟩ : Fin 8) 1 23 true) :: (upperAtom (⟨0, by decide⟩ : Fin 8) 5 17 false) :: (upperAtom (⟨4, by decide⟩ : Fin 8) 2 23 true) :: (upperAtom (⟨1, by decide⟩ : Fin 8) 4 17 false) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 8) 1 20 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 3 16 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 8) 1 15 false)) :: (upperAtom (⟨2, by decide⟩ : Fin 8) 2 15 false) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 2 27 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 1 8 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 8) 1 3 true) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 1 4 true)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 2 15 false)) :: initialAtoms 8 8 : List (LinearAtom 8)), a.Holds d) :
    ∃ j : Fin 3725, codeBox (codeFunctionD8 j.val) d := by sorry
