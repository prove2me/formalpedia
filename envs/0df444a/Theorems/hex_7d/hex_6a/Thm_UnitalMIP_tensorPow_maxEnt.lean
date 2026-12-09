-- Prove2me | Theorems.hex_7d.hex_6a.Thm_UnitalMIP_tensorPow_maxEnt
-- name    : UnitalMIP.tensorPow_maxEnt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-09T21:56:16.218262+00:00
-- url     : https://prove2.me/theorems/7d6a9ff3-288e-5995-807b-2089eeecb855
-- title:
--   The maximally entangled state on $n$ registers is the $n$-th tensor power of the one-copy state
-- statement:
--   For a finite index set $ι$ and every $n$, the $n$-fold tensor power of the maximally entangled operator $|\\Omega\\rangle\\langle\\Omega|$ on $\\mathbb C^\\iota \\otimes \\mathbb C^\\iota$ is the maximally entangled operator on the $n$-fold register algebra, whose index set is $\\mathrm{Fin}\\ n \\to \\iota$:
--   $$\\left(|\\Omega\\rangle\\langle\\Omega|\\right)^{\\otimes n} = |\\Omega_n\\rangle\\langle\\Omega_n|.$$
--
--   Equivalently, a maximally entangled state across $n$ pairs of registers, each pair carrying the same local space, is the tensor power of the one-pair maximally entangled state. This is what lets a parallel-repetition or self-testing argument pass between the one-copy description and the $n$-copy description. The same file proves the multiplicativity of the trace over tensor powers, $\\operatorname{tr}(\\psi^{\\otimes n}) = \\operatorname{tr}(\\psi)^n$, and that positivity and density-matrix-ness are preserved.
-- source:
--   Dong, Jiang, Qin, Yao, Zhou, A Dichotomy for MIP* in the Presence of Unital Noise, arXiv:2609.39318, Section 2: maxEnt and its register-assignment tensor powers, used in the EPR value eprValue.

import Mathlib
import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

theorem UnitalMIP.tensorPow_maxEnt (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    UnitalMIP.tensorPow (UnitalMIP.maxEnt ι) n = UnitalMIP.maxEnt (Fin n → ι) := by sorry
