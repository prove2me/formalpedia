-- Prove2me | Theorems.hex_75.hex_fd.Thm_GL2QFT_Circuits_branchOutputOperands_uniform
-- name    : GL2QFT.Circuits.branchOutputOperands_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T09:00:16.022134+00:00
-- url     : https://prove2.me/theorems/75fd2dc4-6f05-5632-8277-a7320b247967
-- title:
--   Reversible preparation and register layout for the quadratic-branch output arguments
-- statement:
--   Let $D$ be field data with $q>2$. A valid branch register contains a character label $\gamma$ and a split or nonsplit nonzero ratio $(\tau,r)$, with the branch domain and encodings of the mission. Define $s(\tau,r)$ and $n(\tau,r)$ as follows: both are one at $r=\pm1$; away from those ratios,
--   $$
--   (s,n)=\begin{cases}
--   ((1+r)^{-1},1)&\tau=\mathrm{sp},\\
--   (1,r/(1+r))&\tau=\mathrm{ns}.
--   \end{cases}
--   $$
--   The split argument lies in $\mathbb F_q^*$ and the nonsplit argument in $\mathbb F_{q^2}^*$. Let $\widetilde\gamma$ be the prescribed extension label. A uniform Clifford+$T$ circuit prepares the register transformation
--   $$
--   |\gamma,\tau,r\rangle\longmapsto
--   |\gamma,\tau,r\rangle
--   |\gamma,s(\tau,r);\widetilde\gamma,n(\tau,r)\rangle.
--   $$
--   For every $k$, it has Euclidean operator-norm error at most $2^{-k}$ with clean ancillas, uses polynomially many gates in $\log q+k$, and is printed in polynomial time from $D$ and $1^k$.
--
--   The statement also supplies the register-layout facts used when retaining this register as a spectator: its bit code is injective, and a polynomial-time function computes its unary width
--   $$
--   w(D)=\mathrm{labW}(D)+1+2r\,\mathrm{labW}(D).
--   $$
--   This isolates the reversible field arithmetic and layout needed before applying the output character phases. It makes no claim to implement those phases.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko, M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/html/2608.28573v2, §6.4.1, Lemma 6.8 and (108); §6.5.1, Definition 6.17 and (136)–(137); §6.5.3, Lemma 6.29. The mission uses the earlier numbering Definition 6.18, (151)–(152).

import Definitions.hex_fb.hex_ef.Def_GL2QFT_Circuits_BranchOutputOperands
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchOutputOperands QAlgorithms
open QAlgorithms.Complexity

theorem GL2QFT.Circuits.branchOutputOperands_uniform :
    (∀ D : FieldData, 2 < D.q → Function.Injective (gammaFq2BranchCode D)) ∧
    (∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ D : FieldData, 2 < D.q →
        f D.encData = encNat (1 * D.labW + (1 + 2 * D.r * D.labW))) ∧
    UniformlyImplementsOn (fun D => 2 < D.q) gammaFq2BranchCode code
      (fun _ => 1) := by sorry
