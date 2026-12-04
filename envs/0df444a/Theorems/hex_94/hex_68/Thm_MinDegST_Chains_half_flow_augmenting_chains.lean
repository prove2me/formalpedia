-- Prove2me | Theorems.hex_94.hex_68.Thm_MinDegST_Chains_half_flow_augmenting_chains
-- name    : MinDegST.Chains.half_flow_augmenting_chains
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:24.405712+00:00
-- url     : https://prove2.me/theorems/9468d215-a7e8-5ada-9d2f-01760150c26d
-- title:
--   The selected chains are at least half a lower bound on the encoding flow value
-- statement:
--   Take certified tables for a connected graph with a spanning tree of maximum degree at most $k$, a feasible forest, its molecules and regions, and a flow in the path-encoding graph of value at least $Q>0$. Then the output of the extraction encodes a duplicate-free list of at least $Q/2$ augmenting chains.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_e6.hex_ab.Def_MinDegST_AddOne_PathEncoding
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.AddOne MinDegST.Enc

theorem half_flow_augmenting_chains {n : ℕ} {G F : SimpleGraph (Fin n)} {k θ : ℕ} {es fs : List (Fin n × Fin n)}
    {lM : List (Molecule n)} {l𝓡 : List (List (Fin n))} {reg pc ent : ℕ → ℕ} {po : List ℕ}
    {T : Tab} {ord : List ℕ} {ms : List (ℕ × ℕ × ℕ)}
    (conn : G.Connected) (els : IsEdgeListOf G es) (tree : HasSpanningTreeLE G k)
    (forest : IsForestOf G F) (feas : Feasible k F) (fls : IsEdgeListOf F fs)
    (mnd : lM.Nodup) (mol : IsMolDecomp F lM.toFinset) (rnd : ∀ S ∈ l𝓡, S.Nodup)
    (rfam : (l𝓡.map List.toFinset).Nodup)
    (regs : IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset)
    (hms : encMolecules lM = (ms.length :: triples ms).map (fun x : ℕ => (x : ℤ)))
    (out : COut ⟨n, k, es.map (fun e => (e.1.val, e.2.val)), fs.map (fun e => (e.1.val, e.2.val)),
      ms, l𝓡.map (fun S => S.map Fin.val)⟩ reg pc ent po T ord)
    (hθ : 1 ≤ θ) (hn : 1 ≤ n) (φ : EncVtx n → EncVtx n → ℝ)
    (hφ : IsEncFlow G F k θ lM.toFinset (l𝓡.map List.toFinset).toFinset φ) (Q : ℝ) (hQ : 0 < Q)
    (hv : Q ≤ encFlowValue F k lM.toFinset (l𝓡.map List.toFinset).toFinset φ) :
    ∃ lA : List (Chain n),
      encChains lA = (chainsOut ⟨n, k, es.map (fun e => (e.1.val, e.2.val)),
          fs.map (fun e => (e.1.val, e.2.val)), ms, l𝓡.map (fun S => S.map Fin.val)⟩
          reg ent T ord).map (fun x : ℕ => (x : ℤ)) ∧
      lA.Nodup ∧
      (∀ A ∈ lA, IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A) ∧
      Q / 2 ≤ (lA.length : ℝ) := by sorry

end MinDegST.Chains
