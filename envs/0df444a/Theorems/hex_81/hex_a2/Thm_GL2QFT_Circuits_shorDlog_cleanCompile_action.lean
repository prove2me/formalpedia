-- Prove2me | Theorems.hex_81.hex_a2.Thm_GL2QFT_Circuits_shorDlog_cleanCompile_action
-- name    : GL2QFT.Circuits.shorDlog_cleanCompile_action
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T22:18:44.859053+00:00
-- url     : https://prove2.me/theorems/81a28ca4-2bd8-5066-8102-ff43c58dfac9
-- title:
--   Exact action of the compute–copy–uncompute circuit
-- statement:
--   Exact action of the compute–copy–uncompute circuit `ShorCleanCompile.cleanCircuit m W c` on $m+(W+w)$ wires. Let $c$ be a Clifford+T circuit on $w$ wires whose unitary is the linear isometry $u$, let $m\le w$, $W\le w$, and let $c_X : X\to\{0,1\}^m$ be an input code. For every $\psi\in\mathbb{C}^X$, the circuit maps the padded input state $\sum_x\psi_x|c_X(x)\rangle|0^W\rangle|0^w\rangle$ to
--   $$\sum_x \psi_x \sum_{a,k} \mathrm{clean}(u,\mathrm{read},\mathrm{pad}_w(c_X(x)))(a,k)\;|c_X(x)\rangle\,|a\rangle\,|k\oplus \mathrm{pad}_w(c_X(x))\rangle,$$
--   i.e. `push (nativeCode cx) (controlled ψ (fun x => clean u (readOut hW) (padTo w (cx x))))`, where $\mathrm{read}(k)$ is the first $W$ bits of the work word $k$ and $\mathrm{clean}(u,\mathrm{read},i)=(I\otimes u^{-1})\sum_k (u|i\rangle)_k\,|\mathrm{read}(k)\rangle|k\rangle$. No injectivity of $c_X$ and no error estimate are involved.
-- source:
--   Gate-action half of the reduction of GL2QFT.Circuits.shorDlog_cleanRecovery_compile (coherent amplified Shor reduction; C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, Section 6.4.1). The statement is an intermediate circuit stage (Bennett's compute-copy-uncompute), not a statement of the paper.

import Definitions.hex_af.hex_06.Def_GL2QFT_Circuits_ShorCleanCompile
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem GL2QFT.Circuits.shorDlog_cleanCompile_action
    {X : Type} [Fintype X] {m W w : ℕ} (cx : X→Qubits m) (c : List (Instr w))
    (u : EuclideanSpace ℂ (Qubits w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits w))
    (hm : m ≤ w) (hW : W ≤ w) (hu : ∀ v,u v=act (circUnitary c) v)
    (ψ : EuclideanSpace ℂ X) :
    act (circUnitary (ShorCleanCompile.cleanCircuit m W c))
        (embedVec (fun x=>padTo (m+(W+w)) (cx x)) ψ)=
      push (nativeCode cx) (ShorCleanSemanticsRL.controlled ψ
        (fun x=>clean u (readOut hW) (padTo w (cx x)))) := by sorry
