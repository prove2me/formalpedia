-- Prove2me | Theorems.hex_85.hex_0b.Thm_GL2QFT_Circuits_branchRatioSelect_uniform
-- name    : GL2QFT.Circuits.branchRatioSelect_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T14:30:23.814772+00:00
-- url     : https://prove2.me/theorems/850b0c8e-a95b-5b6e-ab2d-cf60450e3e57
-- title:
--   Uniform replacement of the selector by the branch row of a root
-- statement:
--   Let $D$ be field data with $q = p^r > 2$, and let $\mathbb{F}_{q^2} = \mathbb{F}_q[Y]/(F)$. Consider the triples $(c, t, z)$ with $c \in \{0,1\}$, $t \in \mathbb{F}_q$ and $z \in \mathbb{F}_{q^2}$ such that $z^2 - z + t = 0$, where $t \ne 1/4$ if $p$ is odd. For such a triple let
--
--   $$
--   \rho(c, t, z) =
--   \begin{cases}
--   (c,\ 1), & t = 0,\\[2pt]
--   \bigl([\,z \notin \mathbb{F}_q\,],\ x/(1-x)\bigr), & t \ne 0,
--   \end{cases}
--   \qquad x = \begin{cases} z, & c = 0,\\ 1 - z, & c = 1,\end{cases}
--   $$
--
--   be the branch row of the root selected by $c$: the split/nonsplit flag together with the ratio of the selected root to the other root.
--
--   The theorem states that a uniform family of circuits over $\{H, S, T, X, \mathrm{CNOT}\}$, of size $\mathrm{poly}(\log q, \log(1/\varepsilon))$ and printed in polynomial time from the code of $D$, implements
--
--   $$
--   |c\rangle\,|t\rangle\,|z\rangle \ \longmapsto\ |\rho(c, t, z)\rangle\,|t\rangle\,|z\rangle
--   $$
--
--   on all such triples, to operator-norm error $\varepsilon$ and with all ancillas returned to zero. The registers of $t$ and $z$ are unchanged, and the selector qubit is replaced by the row register.
--
--   For the admitted parameters the two roots $z$ and $1 - z$ are different, so the two values of $c$ give different rows and the map is injective. It is the arithmetic stage of the quadratic branching map $B_\gamma$ of Definition 6.18 that turns a root into a row: for $c = 0, 1$ the ratios are $x/y, y/x$ in (151) and $z/z^q, z^q/z$ in (152).
--
--   **Formalization Note** The index set is `RootTriple D`, the row is `branchRatioOf D`, and the two register layouts are `rootTripleCode` and `ratioTripleCode`, all from the definition `GL2QFT_Circuits_BranchRootRatio`. The implemented matrix is the identity on `RootTriple D`, with different input and output codes.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49: the ratios x/y, y/x and z/z^q, z^q/z of the two roots. The displayed statement is an intermediate circuit stage, not a statement of the paper: it is the arithmetic stage used in the reduction of GL2QFT.Circuits.branchRootRatio_uniform.

import Definitions.hex_1a.hex_62.Def_GL2QFT_Circuits_BranchRootRatio

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchRatioSelect_uniform :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (x : RootTriple D) => rootTripleCode D x.val)
    (fun D (x : RootTriple D) => ratioTripleCode D (branchRatioOf D x.val, x.val.2))
    (fun _ => 1) := by sorry
