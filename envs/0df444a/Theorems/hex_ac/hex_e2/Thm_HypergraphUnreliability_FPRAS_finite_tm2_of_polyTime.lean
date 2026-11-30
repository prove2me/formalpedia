-- Prove2me | Theorems.hex_ac.hex_e2.Thm_HypergraphUnreliability_FPRAS_finite_tm2_of_polyTime
-- name    : HypergraphUnreliability.FPRAS.finite_tm2_of_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:10:33.135574+00:00
-- url     : https://prove2.me/theorems/ace2dec5-935d-42d5-941b-a5ca0843da8f
-- title:
--   Polynomial-time multi-tape machines give finite-alphabet TM2 machines
-- statement:
--   Let $f:\alpha\to\beta$ be computable in polynomial time by a multi-tape Turing machine over the binary alphabet, relative to injective bit encodings $\mathrm{enc}_\alpha$ and $\mathrm{enc}_\beta$. Then there is a Mathlib multi-stack Turing machine (`TM2`) that computes $f$ relative to the same encodings within a polynomial number of steps $p(|\mathrm{enc}_\alpha(a)|)$, and **every** stack alphabet of this machine is finite.
--
--   Mathlib's bundled `FinTM2` only requires the input-stack alphabet to be finite. A machine model in which each step is a bounded amount of bit work (such as the fair-bit machines of Theorem 1.1) needs all stack alphabets finite, so this strengthening is what lets polynomial-time multi-tape computations be used as subroutines of such machines.
--
--   **Formalization Note.** Polynomial time on the source side is Complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime`; the target is Mathlib's `Turing.TM2ComputableInPolyTime`. The statement strengthens `Turing.MultiTapeTM.computableInPolyTime_to_tm2` by the finiteness of all alphabets.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, Ch. 1 (multi-tape machines); Complexitylib reverse TM2 compiler (Erik Demaine), https://github.com/cslib-community/cslib-frontier/tree/0ebd4671c2e7278a91f5671c11109bb254ae413c/Complexity/Computability/Machines/Turing/TM2/Reverse; used for the machine model of Theorem 1.1 of Zheng, STOC 2027 submission #37.

import Mathlib
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

namespace HypergraphUnreliability.FPRAS

theorem finite_tm2_of_polyTime {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut) :
    ∃ c : Turing.TM2ComputableInPolyTime encIn encOut f, ∀ k, Finite (c.tm.Γ k) := by sorry

end HypergraphUnreliability.FPRAS
