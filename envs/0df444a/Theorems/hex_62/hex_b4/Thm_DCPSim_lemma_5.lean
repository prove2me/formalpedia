-- Prove2me | Theorems.hex_62.hex_b4.Thm_DCPSim_lemma_5
-- name    : DCPSim.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:45.275341+00:00
-- url     : https://prove2.me/theorems/62b4f023-4e97-53a5-866b-9c4477755fc3
-- title:
--   Lemma 5 — for $x\in\Sigma_\Delta(G)$ an atomic state on $x+X(G)$ exists and is unique up to phase
-- statement:
--   Let $G\le D_n$. For every $x\in\Sigma_\Delta(G)$ there is an atomic state $\psi_x\in\mathrm{Fix}(G)$ with support $x+X(G)$; it is unique up to global phase among the atomic states of $\mathrm{Fix}(G)$ whose support contains $x$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma 5, p. 12

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Lemma 5, p. 12. Let `G ≤ D_n`. For every `x ∈ Σ_Δ(G)` there is an atomic
state `ψ_x ∈ Fix(G)` with support `x + X(G)`; it is unique up to global phase among the atomic
states of `Fix(G)` whose support contains `x`. -/
theorem lemma_5 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (x : Bits n)
    (hx : x ∈ SigmaDelta G) :
    ∃ ψx : Bits n → ℂ, IsAtomic G ψx ∧ supp ψx = {y | y - x ∈ XG G} ∧
      ∀ φ : Bits n → ℂ, IsAtomic G φ → x ∈ supp φ → ∃ l : ℂ, ‖l‖ = 1 ∧ φ = l • ψx := by sorry

end DCPSim
