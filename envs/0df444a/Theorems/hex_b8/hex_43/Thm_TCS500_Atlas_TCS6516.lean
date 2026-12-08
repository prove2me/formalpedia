-- Prove2me | Theorems.hex_b8.hex_43.Thm_TCS500_Atlas_TCS6516
-- name    : TCS500.Atlas.TCS6516
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:05.800174+00:00
-- url     : https://prove2.me/theorems/b843d410-52a6-5ee3-a86a-60d5607e7380
-- title:
--   Area law for gapped two-dimensional Hamiltonians (TCS-6516)
-- statement:
--   For every choice of integers $q\ge2$, $r,g\ge1$ and real numbers $J,\Delta>0$, does there exist a finite constant $C=C(q,r,g,J,\Delta)\ge0$ with the following property? For every square-lattice size $L\ge1$, every Hamiltonian satisfying the locality, norm, incidence, unique-ground-state and global-gap conditions below, and every subset $A\subseteq\Lambda_L$, its ground state satisfies
--
--   $$
--   S(\rho_A)\le C\,|\partial A|.
--   $$
--
--    The constant must be independent of $L$, the region and the particular interaction matrices. This is an entropy area law for general uniformly gapped two-dimensional local systems.
--
--   Let $\Lambda_L=\{1,\ldots,L\}^2$, with open boundaries and a copy of $\mathbb C^q$ at each site. The full Hilbert space is $\mathcal H_L=\bigotimes_{x\in\Lambda_L}\mathbb C^q$, with the standard product basis and inner product $\langle u,v\rangle=u^\dagger v$. Dagger denotes conjugate transpose. A Hamiltonian is a Hermitian operator $H=\sum_a h_a$, with a finite list of Hermitian interaction terms. Each term acts as identity outside a specified nonempty support $X_a\subseteq\Lambda_L$. Its support has diameter at most $r$ in the maximum-coordinate distance $d_\infty(x,y)=\max\{|x_1-y_1|,|x_2-y_2|\}$. A one-site support has diameter zero. Each site belongs to at most $g$ listed supports; terms with equal supports are counted separately. Every term has operator norm at most $J$, where $\|T\|=\sup_{\|v\|=1}\|Tv\|$ and $\|v\|=\sqrt{\langle v,v\rangle}$. The terms need not be positive, commute, be translation invariant or admit a common energy-minimizing state.
--
--   List the eigenvalues of $H$, with multiplicity, as $E_0\le E_1\le\cdots$. Its lowest eigenspace is required to have dimension one and $E_1-E_0\ge\Delta$. Choose a unit eigenvector $\psi$ for $E_0$. Uniqueness means uniqueness up to global phase, so $|\psi\rangle\langle\psi|$ is uniquely specified. The gap condition concerns the entire Hamiltonian only. No lower gap bound is assumed for subregions or subsets of its interaction terms. Both $J$ and $\Delta$ are in the same fixed energy units.
--
--   For $A\subseteq\Lambda_L$, let $A^c=\Lambda_L\setminus A$ and let $\rho_A=\operatorname{Tr}_{A^c}(|\psi\rangle\langle\psi|)$. Partial trace is defined in product-basis indices by
--
--   $$
--   (\rho_A)_{u,v}=\sum_z\psi_{(u,z)}\,\overline{\psi_{(v,z)}},
--   $$
--
--    where $u,v$ index basis configurations on $A$, $z$ ranges over configurations on $A^c$, and tuples are placed in the original site order. This is a positive semidefinite Hermitian matrix of trace one. If its eigenvalues are $\lambda_1,\ldots,\lambda_D$, its entropy in bits is $S(\rho_A)=-\sum_{j=1}^D\lambda_j\log_2\lambda_j$, with $0\log_2 0=0$.
--
--   The geometric boundary $\partial A$ consists of unordered nearest-neighbor lattice edges $\{x,y\}$ with exactly one endpoint in $A$, where $|x_1-y_1|+|x_2-y_2|=1$. Its cardinality is measured in lattice units and is defined by geometry, even if a particular Hamiltonian has no term crossing an edge. No exterior vertices or periodic wrap-around edges are added. Regions may be disconnected or touch the exterior boundary. Empty and full regions have zero entropy and zero internal boundary. The interaction matrices may have arbitrary complex entries and may vary with location and with $L$. There is no finite input encoding, state-preparation task, efficient computation requirement or frustration-free assumption. The question asks for a uniform mathematical entropy bound across all the specified finite systems.
--
--   Supply a complete Lean-checked proof of the universal statement with the displayed order of quantifiers, or a complete Lean-checked proof of its logical negation. A negative answer fixes one choice of $q,r,g,J,\Delta$ and shows that for every finite $C\ge0$, there is an admissible system and region violating the bound. Equivalently, it may exhibit a sequence with these same fixed local parameters, unique ground states, gaps at least $\Delta$, and unbounded ratios $S(\rho_A)/|\partial A|$ on nontrivial regions. Allowing the gap to close, the interaction norm or local dimension to grow, or the lowest eigenspace to become degenerate does not refute this statement. A positive result for frustration-free or locally gapped systems, only one family of interactions, or an entropy bound with an unbounded extra logarithmic or subpolynomial factor does not prove it. No algorithm for finding the ground state is required. The statement is an exact yes/no bound; a fixed additive approximation to individual entropies is not a substitute.
-- source:
--   TCS-6516, Area law for gapped two-dimensional Hamiltonians, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6516. Matthew B. Hastings An Area Law for One Dimensional Quantum Systems, Journal of Statistical Mechanics P08024 (2007); corrected arXiv version 10 July 2018 https://arxiv.org/abs/0705.2024v4. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Hamiltonians.lean (Atlas500.B.tcs6516).

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

theorem TCS500.Atlas.TCS6516 :
    Atlas500.B.tcs6516 := by sorry
