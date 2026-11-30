-- Prove2me | Theorems.hex_65.hex_f6.Thm_RealPinwheel_FiveSixths_covered_fragment_D8_0225
-- name    : RealPinwheel.FiveSixths.covered_fragment_D8_0225
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T08:51:45.390569+00:00
-- url     : https://prove2.me/theorems/65f63550-cd2a-41a8-9baa-66961af67242
-- title:
--   Real-domain coverage fragment D8 225
-- statement:
--   Let $R_\Gamma$ be the real vectors satisfying this fragment's strict and non-strict coordinate restrictions, positivity, ordering, and the initial density or potential bound. The source's annotated word boxes cover this region:
--
--   $$R_\Gamma\subseteq\bigcup_{j<N}B_j.$$
--
--   The exact arithmetic proof is independent of rationality of the real vector. Complementary coordinate cuts connect these fragments to the initial domain.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate family D8; exact real-domain coverage fragment.

import Definitions.hex_5a.hex_77.Def_RealPinwheel_FiveSixths_LinearFragment
import Definitions.hex_7f.hex_1d.Def_RealPinwheel_FiveSixths_CodeFunctionD8
open RealPinwheel.FiveSixths

theorem RealPinwheel.FiveSixths.covered_fragment_D8_0225 (d : Fin 8 → ℝ) (hΓ : ∀ a ∈ ((upperAtom (⟨4, by decide⟩ : Fin 8) 1 15 false) :: (upperAtom (⟨2, by decide⟩ : Fin 8) 1 10 true) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 8) 1 24 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 8) 1 16 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 1 14 false)) :: (upperAtom (⟨1, by decide⟩ : Fin 8) 1 7 true) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 3 40 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 8) 1 2 true) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 3 7 false)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 1 3 true)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 1 4 true)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 2 15 false)) :: initialAtoms 8 8 : List (LinearAtom 8)), a.Holds d) :
    ∃ j : Fin 3725, codeBox (codeFunctionD8 j.val) d := by sorry
