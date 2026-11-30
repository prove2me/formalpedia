-- Prove2me | Theorems.hex_77.hex_a2.Thm_WeightedThreeSetPacking_Main_tongXuFueled_multitape_polytime
-- name    : WeightedThreeSetPacking.Main.tongXuFueled_multitape_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:28.745804+00:00
-- url     : https://prove2.me/theorems/77a27aff-28e5-4301-b4c7-ea017f2f03dc
-- title:
--   The fueled Tong–Xu algorithm is polynomial-time on multi-tape Turing machines
-- statement:
--   Let $\mathcal A$ be the Tong–Xu algorithm for maximum weight 3-set packing in which every local search is given its explicit polynomial fuel (Phase I: $3n^5+1$ improvement rounds on each residual instance; Phase II scaled Berman search: $121|E|^3+1$ rounds). Inputs are encoded by $\mathrm{enc}_{\mathrm{in}}$ and outputs by $\mathrm{enc}_{\mathrm{out}}$ (self-delimiting binary codes; both are injective, which is assumed as hypotheses here).
--
--   Then $\mathcal A$ is computable in polynomial time by a deterministic multi-tape Turing machine over the binary alphabet with finitely many states: there are polynomially bounded $t,s:\mathbb N\to\mathbb N$ such that on input $\mathrm{enc}_{\mathrm{in}}(I)$ the machine halts with output $\mathrm{enc}_{\mathrm{out}}(\mathcal A(I))$ within $t(|\mathrm{enc}_{\mathrm{in}}(I)|)$ steps and space $s(|\mathrm{enc}_{\mathrm{in}}(I)|)$.
--
--   This is the polynomial running-time claim of §4.3 stated in the multi-tape machine model of Complexitylib, whose closure combinators (composition, folds over lists, binary arithmetic) are the natural tools for the staged implementation; it transfers to Mathlib's `TM2ComputableInPolyTime` by the bridge `Turing.MultiTapeTM.computableInPolyTime_to_tm2`.
--
--   **Formalization Note** The embeddings $\mathrm{enc}_{\mathrm{in}},\mathrm{enc}_{\mathrm{out}}$ into `List Bool` are built from injectivity proofs passed as hypotheses, so the statement does not depend on any particular proof of injectivity.
-- source:
--   Tong and Xu, Breaking the 3/2 Barrier for Maximum Weight 3-Set Packing, arXiv:2610.10036v1, §3 p. 6 (input encoding) and §4.3 pp. 25–26 (Turing-machine implementation)

import Definitions.hex_a2.hex_0c.Def_WeightedThreeSetPacking_Main_AlgorithmFueled
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime

namespace WeightedThreeSetPacking.Main

theorem tongXuFueled_multitape_polytime (hI : Function.Injective encodeInput)
    (hO : Function.Injective encodeOutput) :
    Turing.MultiTapeTM.ComputableInPolyTime tongXuAlgorithmFueled
      ⟨encodeInput, hI⟩ ⟨encodeOutput, hO⟩ := by sorry

end WeightedThreeSetPacking.Main
