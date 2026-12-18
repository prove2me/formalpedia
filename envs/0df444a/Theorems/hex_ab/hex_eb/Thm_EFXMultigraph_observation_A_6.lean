-- Prove2me | Theorems.hex_ab.hex_eb.Thm_EFXMultigraph_observation_A_6
-- name    : EFXMultigraph.observation_A_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:12.595551+00:00
-- url     : https://prove2.me/theorems/abeba749-df47-5b5c-ad94-26b87ad8f1bf
-- title:
--   Observation A.6 — every step of Algorithm 5 keeps two EFX-feasible partitions of E_{i,j} and the v_j-imbalance order
-- statement:
--   Observation A.6 (arXiv:2606.18665v1, p. 31). Run Algorithm 5 on agents $i\ne j$ with cancelable valuations. At every step $t$, $E_{i,j}=Y^{(t)}_1\sqcup Y^{(t)}_2=Z^{(t)}_1\sqcup Z^{(t)}_2$, $(Y^{(t)}_1,Y^{(t)}_2)$ is EFX-feasible for $j$, $(Z^{(t)}_1,Z^{(t)}_2)$ is EFX-feasible for $i$, and $|v_j(Y^{(t)}_1)-v_j(Y^{(t)}_2)|\le|v_j(Z^{(t)}_1)-v_j(Z^{(t)}_2)|$.
--
--   Differences from the source:
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Observation A.6, p. 31 (PDF 31)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Observation A.6 (arXiv:2606.18665v1, p. 31). Run Algorithm 5 on agents `i ≠ j` with cancelable
valuations. At every step `t` (`1 ≤ t ≤ k + 1`), `E_{i,j} = Y^{(t)}_1 ⊔ Y^{(t)}_2 = Z^{(t)}_1 ⊔ Z^{(t)}_2`,
and: 1. `(Y^{(t)}_1, Y^{(t)}_2)` is EFX-feasible for agent `j`; 2. `(Z^{(t)}_1, Z^{(t)}_2)` is
EFX-feasible for agent `i`; 3. `|v_j(Y^{(t)}_1) − v_j(Y^{(t)}_2)| ≤ |v_j(Z^{(t)}_1) − v_j(Z^{(t)}_2)|`. -/
theorem observation_A_6 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (i j : Fin n)
    (hij : i ≠ j) (T : Alg5Trace (Fin m)) (hT : Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T) :
    ∀ t, 1 ≤ t → t ≤ T.k + 1 →
      (Disjoint (T.Y t).1 (T.Y t).2 ∧ (T.Y t).1 ∪ (T.Y t).2 = I.graph.Eij i j) ∧
      (Disjoint (T.Z t).1 (T.Z t).2 ∧ (T.Z t).1 ∪ (T.Z t).2 = I.graph.Eij i j) ∧
      EFXFeasiblePair (I.v j) (T.Y t).1 (T.Y t).2 ∧
      EFXFeasiblePair (I.v i) (T.Z t).1 (T.Z t).2 ∧
      imbalance (I.v j) (T.Y t) ≤ imbalance (I.v j) (T.Z t) := by sorry

end EFXMultigraph
