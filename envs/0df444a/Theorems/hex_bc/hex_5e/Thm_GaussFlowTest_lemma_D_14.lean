-- Prove2me | Theorems.hex_bc.hex_5e.Thm_GaussFlowTest_lemma_D_14
-- name    : GaussFlowTest.lemma_D_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:15.294082+00:00
-- url     : https://prove2.me/theorems/bc5e257c-5bd7-51a6-a8b6-2ba888adef29
-- title:
--   Lemma D.14 — explicit states $\sqrt{1-t^2}|\phi\rangle+t|\zeta\rangle$ at distance exactly $t$ ($0\le t\le1/5$) for every family
-- statement:
--   For $0\le t\le1/5$ the states $\psi_t=\sqrt{1-t^2}|\phi\rangle+t|\zeta\rangle$ (D.154) satisfy $d_T(\psi_t)=t$ (D.155) for: the fermionic Gaussian pair $(|0000\rangle,|1111\rangle)$ (distance to $G_F$ and to $G_F^+$; after one Majorana operator, to $G_F^-$ and $G_F$), the Slater pair $(|e_1\wedge e_2\rangle,|e_3\wedge e_4\rangle)$, the centered Gaussian and vacuum pair $(|0\rangle,|1\rangle)$, the coherent pair $(|0\rangle,|2\rangle)$ and the full Gaussian pair $(|0\rangle,|3\rangle)$; the fermionic examples use four modes, the bosonic ones one mode, and adding modes in vacuum preserves the distances.
--
--   Differences from the source:
--   - encoding: orbitals $e_j$; added vacuum modes → the first four fermionic modes of $n\ge4$; the bosonic example in mode $0$ of $n+1$ modes; reason: a passive unitary maps orthonormal orbitals to modes
-- source:
--   arXiv:2609.40270v1, Lemma D.14, p. 42

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Lemma D.14** (states with prescribed target distance), arXiv:2609.40270v1, p. 42.
For `0 ≤ t ≤ 1/5` the states `ψ_t = √(1 − t²)|ϕ⟩ + t|ζ⟩` (D.154) have `d_T(ψ_t) = t` (D.155) for:
fermionic Gaussian `(|0000⟩, |1111⟩)` (also to `G_F^+`, and after one Majorana operator to the odd
family `G_F^−`); Slater `(|e₁∧e₂⟩, |e₃∧e₄⟩)`; centered Gaussian and vacuum `(|0⟩, |1⟩)`; coherent
`(|0⟩, |2⟩)`; full Gaussian `(|0⟩, |3⟩)`. Fermionic examples use four modes and bosonic ones one mode;
further modes are in vacuum (`n ≥ 4` fermionic modes, `n + 1` bosonic modes, the example in mode 0). -/
theorem lemma_D_14 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 5) :
    (∀ n : ℕ, (hn : 4 ≤ n) →
      distTo (twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4)))) (Gf n) = t ∧
      distTo (twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))))
        (GFsig n 0) = t ∧
      distTo (fvec ((majorana n ⟨0, by omega⟩).mulVec (fun x =>
        twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))) x))) (GFsig n 1) = t ∧
      distTo (fvec ((majorana n ⟨0, by omega⟩).mulVec (fun x =>
        twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))) x))) (Gf n) = t ∧
      distTo (twoState t (fvec (basisVec n (occRange n 0 2))) (fvec (basisVec n (occRange n 2 4))))
        (slaterSet n) = t) ∧
    (∀ n : ℕ,
      distTo (twoState t (bket (Pi.single (0 : Fin (n + 1)) 0)) (bket (Pi.single (0 : Fin (n + 1)) 1)))
        (Gb0 (n + 1)) = t ∧
      distTo (twoState t (bket (Pi.single (0 : Fin (n + 1)) 0)) (bket (Pi.single (0 : Fin (n + 1)) 1)))
        (phaseOrbit (bvac (n + 1))) = t ∧
      distTo (twoState t (bket (Pi.single (0 : Fin (n + 1)) 0)) (bket (Pi.single (0 : Fin (n + 1)) 2)))
        (Coh (n + 1)) = t ∧
      distTo (twoState t (bket (Pi.single (0 : Fin (n + 1)) 0)) (bket (Pi.single (0 : Fin (n + 1)) 3)))
        (Gb (n + 1)) = t) := by sorry

end GaussFlowTest
