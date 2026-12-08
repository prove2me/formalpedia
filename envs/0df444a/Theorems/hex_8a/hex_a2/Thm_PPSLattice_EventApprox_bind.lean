-- Prove2me | Theorems.hex_8a.hex_a2.Thm_PPSLattice_EventApprox_bind
-- name    : PPSLattice.EventApprox.bind
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:28:20.902291+00:00
-- url     : https://prove2.me/theorems/8aa2efb2-ab30-5aa7-bcab-73d7d5871e6d
-- title:
--   Additive event approximation under probabilistic composition
-- statement:
--   If the initial laws have additive event error ε and the two conditional sampling kernels have error at most δ for every initial value, then sampling the initial value and applying the corresponding kernel gives additive event error at most ε+δ.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, §3 (statistical closeness and computational indistinguishability), §3.1 and Assumption 3.4, and §4.4 (hybrid arguments). These are general lemmas underlying the finite-coin implementation.

import Mathlib
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

open PPSLattice
open scoped ENNReal BigOperators

theorem PPSLattice.EventApprox.bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) := by sorry
