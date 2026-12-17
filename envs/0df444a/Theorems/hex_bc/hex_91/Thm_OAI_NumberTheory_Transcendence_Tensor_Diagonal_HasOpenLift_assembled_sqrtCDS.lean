-- Prove2me | Theorems.hex_bc.hex_91.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_HasOpenLift_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:22.526133+00:00
-- url     : https://prove2.me/theorems/bc913fb9-a70d-505e-88ea-5d2a3400941d
-- title:
--   Ordering exposed ports to lift boundary flows without changing signed area
-- statement:
--   On a finite four-port map in which any two vertices are connected, every set of unpaired ports admits an ordering without repetition such that every zero-sum list of rational planar boundary vectors lifts to a balanced flow with the prescribed total signed area.
--
--   $$
--   \begin{gathered}
--   \sum_{i=1}^{k} l_i=0\quad\Longrightarrow\quad
--   \exists u,\quad u(d_i)=l_i,\quad \sum_{p=0}^3 u(v,p)=0,\\
--   u(\operatorname{flip}d)=-u(d)\ \ (d\notin\{d_1,\ldots,d_k\}),\\
--   \sum_{v\in V} A(u_{v,0},u_{v,1},u_{v,2},u_{v,3})=A(l).
--   \end{gathered}
--   $$
--
--   For a list $l$ of rational planar vectors, let $A(l)=\sum_{i<j}\det(l_i,l_j)$. The total area is the sum of $A$ over the cyclic lists of four vectors at the vertices. The ordered ports $d_1,\ldots,d_k$ enumerate the given set. The involution $\operatorname{flip}$ pairs ports and fixes unpaired ones. All unselected unpaired ports carry zero flow.
--
--   An order determined independently of the vectors allows one boundary prescription to serve all subsequent flow substitutions.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L103-L105 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift := by sorry
