-- Prove2me | Theorems.hex_d2.hex_98.Thm_QuantumOnePCA369_PauliPCA_affine_point_uniform
-- name    : QuantumOnePCA369.PauliPCA.affine_point_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:04:09.289225+00:00
-- url     : https://prove2.me/theorems/d2986551-0c73-586d-8a2c-b076628000d8
-- title:
--   For fixed $x$, $A_rx+c_r$ is uniform on $\mathbb F_2^m$ (Lemma 3.5)
-- statement:
--   Let $m\ge0$ and let $(A,c)$ range over $\mathrm{Sym}_m(\mathbb F_2)\times\mathbb F_2^m$, where $\mathrm{Sym}_m(\mathbb F_2)$ is the set of symmetric $m\times m$ matrices over $\mathbb F_2$. Fix $x\in\mathbb F_2^m$. Then the point $Ax+c$ is uniformly distributed on $\mathbb F_2^m$ when $(A,c)$ is uniform:
--
--   1. for every $u\in\mathbb F_2^m$, $\#\{(A,c):Ax+c=u\}=|\mathrm{Sym}_m(\mathbb F_2)|$;
--   2. for every $f:\mathbb F_2^m\to\mathbb C^{d\times d}$,
--   $$\sum_{(A,c)}f(Ax+c)=|\mathrm{Sym}_m(\mathbb F_2)|\sum_{u\in\mathbb F_2^m}f(u).$$
--
--   This is the first step of the proof of Lemma 3.5 (unbiasedness of the affine Pauli estimator): for each fixed $x$, the sampled Pauli $\sigma_{x,A_rx+c_r}$ has a uniformly random $z$-component, so averaging over the draw reproduces the full Pauli sum and, by completeness, the block $(\langle s|\otimes I)\rho(|s\rangle\otimes I)$.
--
--   **Formalization Note** $\mathrm{Sym}_m(\mathbb F_2)$ is the platform type `SymF2 m`; part 2 is stated for matrix-valued $f$, as used for the estimators.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.5 (p. 9): "For fixed $x$, $A_rx+c_r$ is uniform. Hence, $\mathbb E\big[\sum_x\mathbf 1\{s^{(r,x,j)}=s\}\cdot O^{(r,x,j)}\sigma_{x,A_rx+c_r}\big]=\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\sigma_{x,z}$", where (Algorithm 3, lines 4–5) $A_r\sim\mathrm{Unif}(\mathrm{Sym}_{n-\ell}(\mathbb F_2))$ and $c_r\sim\mathrm{Unif}(\mathbb F_2^{n-\ell})$ independently.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem affine_point_uniform :
    ∀ {m d : ℕ} (x u : Bits m), (Finset.univ.filter (fun q : SymF2 m × Bits m => q.1.1.mulVec x + q.2 = u)).card = Fintype.card (SymF2 m) ∧ ∀ f : Bits m → Matrix (Fin d) (Fin d) ℂ, ∑ q : SymF2 m × Bits m, f (q.1.1.mulVec x + q.2) = Fintype.card (SymF2 m) • ∑ v, f v := by sorry

end QuantumOnePCA369.PauliPCA
