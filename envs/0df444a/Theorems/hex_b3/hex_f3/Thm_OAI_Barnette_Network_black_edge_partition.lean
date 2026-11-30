-- Prove2me | Theorems.hex_b3.hex_f3.Thm_OAI_Barnette_Network_black_edge_partition
-- name    : OAI.Barnette.Network.black_edge_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T02:40:52.509206+00:00
-- url     : https://prove2.me/theorems/b3f3ce7f-da0e-4cd3-813a-047560f3728d
-- title:
--   The stars of the black vertices partition the edges of a properly two-colored network
-- statement:
--   Let $N$ be an oriented network with finite vertex set $V$, finite edge set $E$, and tail and head maps $t,h:E\to V$. The star of $v\in V$ is $\operatorname{st}(v)=\{e\in E: t(e)=v\text{ or }h(e)=v\}$. Let $B\subseteq V$ be a set of black vertices such that every edge has exactly one black endpoint: $t(e)\in B$ if and only if $h(e)\notin B$.
--
--   **Theorem.** For every set of edges $K\subseteq E$
--
--   $$\sum_{v\in B}\big|\operatorname{st}(v)\cap K\big|=|K| .$$
--
--   Equivalently, the stars of the black vertices partition $E$, since every edge lies in the star of exactly one black vertex. With $K=E$ in a cubic graph this gives $|E|=3|B|$, and for smaller $K$ it counts the edges of $K$ by their black endpoints. This counting is used for minors of dual networks and for the face count of cubic bipartite plane graphs.
--
--   **Formalization Note** The black set is a predicate `black : V → Prop` and the sum runs over `Finset.univ.filter black`; $\operatorname{st}(v)\cap K$ is written `(N.star v).filter fun e => e ∈ K`. No simplicity or regularity is assumed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Hamiltonian/MinorDuality.lean#L158-L177

import Mathlib
import Definitions.hex_cb.hex_54.Def_BarnetteHamiltonian
import Definitions.hex_bd.hex_87.Def_OAI_Combinatorics_Hamiltonian_Network
import Definitions.hex_e7.hex_56.Def_OAI_Combinatorics_Hamiltonian_CutSpaces
import Definitions.hex_c6.hex_23.Def_OAI_Combinatorics_Hamiltonian_FlowCircuits
import Definitions.hex_83.hex_82.Def_OAI_Combinatorics_Hamiltonian_Bonds
import Definitions.hex_7f.hex_4e.Def_OAI_Combinatorics_Hamiltonian_Quotients
import Definitions.hex_2d.hex_92.Def_OAI_Combinatorics_Hamiltonian_DiskRegions
import Definitions.hex_39.hex_ba.Def_OAI_Combinatorics_Hamiltonian_StateDisk
import Definitions.hex_e7.hex_40.Def_OAI_Combinatorics_Hamiltonian_Circulation
import Definitions.hex_ea.hex_dc.Def_OAI_Combinatorics_Hamiltonian_TriangleSystem
import Definitions.hex_08.hex_4a.Def_OAI_Combinatorics_Hamiltonian_ColoredDual
import Definitions.hex_e6.hex_f7.Def_OAI_Combinatorics_Hamiltonian_CycleReversal
import Definitions.hex_f0.hex_88.Def_OAI_Combinatorics_Hamiltonian_PairPhases
import Definitions.hex_93.hex_5f.Def_OAI_Combinatorics_Hamiltonian_PairPolynomials
import Definitions.hex_f3.hex_3f.Def_OAI_Combinatorics_Hamiltonian_Forest
import Definitions.hex_1d.hex_7f.Def_OAI_Combinatorics_Hamiltonian_Contraction
import Definitions.hex_94.hex_12.Def_OAI_Combinatorics_Hamiltonian_MinorDuality

open OAI OAI.Barnette OAI.Barnette.Network
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype F] in
theorem OAI.Barnette.Network.black_edge_partition (black : V → Prop)
    (hc : ∀ e, black (N.tail e) ↔ ¬black (N.head e)) (K : Finset E) :
    ∑ v ∈ Finset.univ.filter black, ((N.star v).filter fun e => e ∈ K).card = K.card := by sorry
