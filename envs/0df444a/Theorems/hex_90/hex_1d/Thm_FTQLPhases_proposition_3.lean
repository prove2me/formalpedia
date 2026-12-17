-- Prove2me | Theorems.hex_90.hex_1d.Thm_FTQLPhases_proposition_3
-- name    : FTQLPhases.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:33.706809+00:00
-- url     : https://prove2.me/theorems/901d3394-2d98-5449-a9f3-506bb6fd1455
-- title:
--   Proposition 3 — mutually disconnected supports on $\Theta$ have mutually disconnected syndromes on $\Gamma$
-- statement:
--   For a qudit stabilizer code with (measured) generating set $S_0$, an excitation graph $\Gamma$ on $S_0$ in which every vertex lies in an edge, and the induced qudit graph $\Theta$: if the supports of two Pauli operators $P_1,P_2$ are mutually disconnected on $\Theta$, then the supports of their syndromes $\partial P_1,\partial P_2$ are mutually disconnected on $\Gamma$.
--
--   Differences from the source:
--   - encoding: Pauli operators P₁, P₂ ∈ 𝒫 → Pauli operators up to phase (vectors V → Z_d²); reason: supports and syndromes do not depend on the phase
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Proposition 3, p. 38 (Appendix F 1)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Proposition 3, p. 38 (Appendix F 1).
Any stabilizer code with measured generators `S_{sel i}`, any excitation graph `Γ` in which every
vertex lies in an edge (the requirement of Appendix F 1, used in the proof), `Θ` the induced qudit
graph. No geometric locality or asymptotics.
-/

open Matrix

namespace FTQLPhases

/-- **Proposition 3.** If the supports of two Pauli operators are mutually disconnected on `Θ`,
then the supports of their syndromes are mutually disconnected on `Γ`. -/
theorem proposition_3 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]
    (Cd : StabCode V d) (S : SSData V d Cd) (hΓ : ∀ s, ∃ s', S.Γ.Adj s s')
    (P₁ P₂ : PauliVec V d) (h : MutDisconnected S.Θ (pvSupp P₁) (pvSupp P₂)) :
    MutDisconnected S.Γ (S.synSupp (Cd.synd S.sel P₁)) (S.synSupp (Cd.synd S.sel P₂)) := by sorry

end FTQLPhases
