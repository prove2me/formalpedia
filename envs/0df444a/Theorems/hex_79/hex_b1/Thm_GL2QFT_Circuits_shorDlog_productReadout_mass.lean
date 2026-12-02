-- Prove2me | Theorems.hex_79.hex_b1.Thm_GL2QFT_Circuits_shorDlog_productReadout_mass
-- name    : GL2QFT.Circuits.shorDlog_productReadout_mass
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T16:44:58.735911+00:00
-- url     : https://prove2.me/theorems/79b1acde-b3c6-54bf-828f-80c7d1aa71f8
-- title:
--   Decoded event probabilities of independent coherent Fourier trials
-- statement:
--   Let $N\ge1$, let $d$ be a residue modulo $N$, and run $M$ ideal Fourier trials with the power-product labels retained. Encode the triples of frequency and label tuples injectively into the computational basis of a physical register. Suppose its first $W$ bits encode the value of a specified classical decoder applied to the two frequency tuples. The physical vector has norm one. For each answer word $s$, the probability that the measured word differs from $s$ is precisely
--   $$\sum_{u,v:\,\operatorname{word}(\operatorname{decode}(u,v))\ne s}
--   \prod_{i=1}^{M} P_d(u_i,v_i),$$
--   where $P_d(u_i,v_i)$ is the one-trial probability obtained by summing the squared amplitudes over all oracle labels. This also covers zero trials and a cyclic group of order one.
-- source:
--   Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. The finite product law and injective physical readout are specialized to this mission. Ronald de Wolf, Quantum Computing: Lecture Notes, §§2.1–2.2 (measurement and tensor products), https://arxiv.org/abs/1907.09415.

import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.shorDlog_productReadout_mass
    {N M W w : ℕ} [NeZero N] (d : ZMod N)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (hw : W ≤ w)
    (pack : Outcomes N M ↪ Qubits w)
    (hpack : ∀ p, readOut hw (pack p) = word W (decode N W (transcript p.1 p.2.1))) :
    let z := push pack (productState (M := M) (trialAmp d))
    ‖z‖ = 1 ∧ ∀ answer, badMass (readOut hw) answer z = idealBad M W d decode answer := by sorry
