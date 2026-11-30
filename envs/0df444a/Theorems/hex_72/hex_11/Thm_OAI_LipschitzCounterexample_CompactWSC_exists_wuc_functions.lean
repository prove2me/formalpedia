-- Prove2me | Theorems.hex_72.hex_11.Thm_OAI_LipschitzCounterexample_CompactWSC_exists_wuc_functions
-- name    : OAI.LipschitzCounterexample.CompactWSC.exists_wuc_functions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T20:40:43.570751+00:00
-- url     : https://prove2.me/theorems/72113c0c-a3c0-451f-b90f-fcd0dad67ffc
-- title:
--   Weakly unconditionally Cauchy families of smooth test functions
-- statement:
--   Triangular rows are finite sequences of pairs (smooth $1$-Lipschitz test $f_j$ with $f_j(0)=0$, molecular data $a_i$ supported in $K$ of cost $\le C$ and within $\rho$ of the sequence $\mu$) with $\langle a_i,f_j\rangle\ge4\alpha$ for $j\le i$ and $|\langle a_i,f_j\rangle|\le\alpha$ for $i<j$; a family of rows is rich if it contains rows of every length. Let $Q\supseteq K$ be compact and convex, $C\ge0$, $\alpha>0$, and suppose the triangular rows are rich. Then there are smooth $w_i$ with $w_i(0)=0$ and row items $a_i$ with $\langle a_i,w_i\rangle\ge\alpha/2$, such that every signed partial sum is uniformly Lipschitz on $Q$:
--   $$
--   x\mapsto\sum_{i<n}c_i\,w_i(x)\ \text{is }2\text{-Lipschitz on }Q\quad\text{whenever }|c_i|\le1 .
--   $$
--
--   These functions are the Lipschitz form of a weakly unconditionally Cauchy family of functionals.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzEquivalence/WUCFunctions.lean#L89-L132

import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates
import Definitions.hex_fc.hex_18.Def_OAI_Analysis_LipschitzEquivalence_SlowAngles
import Definitions.hex_2f.hex_23.Def_OAI_Analysis_LipschitzEquivalence_RotatingStages
import Definitions.hex_a1.hex_b6.Def_OAI_Analysis_LipschitzEquivalence_HilbertBijection
import Definitions.hex_1c.hex_3d.Def_OAI_Analysis_LipschitzEquivalence_LocalOrthogonality
import Definitions.hex_f9.hex_5c.Def_OAI_Analysis_LipschitzEquivalence_SeparableCoordinates
import Definitions.hex_cc.hex_7f.Def_OAI_Analysis_LipschitzEquivalence_LocalLipschitz
import Definitions.hex_c7.hex_18.Def_OAI_Analysis_LipschitzEquivalence_CompactLipschitz
import Definitions.hex_3d.hex_7d.Def_OAI_Analysis_LipschitzEquivalence_CompactLocalization
import Definitions.hex_28.hex_5a.Def_OAI_Analysis_LipschitzEquivalence_CompleteContinuity
import Definitions.hex_84.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_SupportedDuality
import Definitions.hex_c3.hex_17.Def_OAI_Analysis_LipschitzEquivalence_Multipliers
import Definitions.hex_01.hex_95.Def_OAI_Analysis_LipschitzEquivalence_FiniteReduction
import Definitions.hex_35.hex_37.Def_OAI_Analysis_LipschitzEquivalence_FiniteMultipliers
import Definitions.hex_6d.hex_45.Def_OAI_Analysis_LipschitzEquivalence_CompactSupports
import Definitions.hex_95.hex_54.Def_OAI_Analysis_LipschitzEquivalence_CompactReduction
import Definitions.hex_70.hex_16.Def_OAI_Analysis_LipschitzEquivalence_CauchyReduction
import Definitions.hex_8f.hex_c1.Def_OAI_Analysis_LipschitzEquivalence_HilbertBlocks
import Definitions.hex_a8.hex_a9.Def_OAI_Analysis_LipschitzEquivalence_SmoothHilbert
import Definitions.hex_65.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MolecularApproximation
import Definitions.hex_55.hex_09.Def_OAI_Analysis_LipschitzEquivalence_FiniteRows
import Definitions.hex_84.hex_6e.Def_OAI_Analysis_LipschitzEquivalence_SmoothCalculus
import Definitions.hex_61.hex_5f.Def_OAI_Analysis_LipschitzEquivalence_EnergyEstimates
import Definitions.hex_22.hex_f3.Def_OAI_Analysis_LipschitzEquivalence_SmoothRows
import Definitions.hex_56.hex_aa.Def_OAI_Analysis_LipschitzEquivalence_BlockSelection
import Definitions.hex_0d.hex_6c.Def_OAI_Analysis_LipschitzEquivalence_SmoothMultiplier
import Definitions.hex_88.hex_13.Def_OAI_Analysis_LipschitzEquivalence_DetectingSequence
import Definitions.hex_ac.hex_71.Def_OAI_Analysis_LipschitzEquivalence_WUCFunctions

open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.CompactWSC
universe uH
open scoped ContDiff BigOperators NNReal Topology
open Set Filter FreeSpace
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem OAI.LipschitzCounterexample.CompactWSC.exists_wuc_functions {K Q : Set H} (hQ : IsCompact Q) (hQc : Convex ℝ Q)
    (hKQ : K ⊆ Q) {C ρ α : ℝ} {μ : ℕ → Space H} (hC : 0 ≤ C) (hα : 0 < α)
    (hRich : (triangularRows K C ρ α μ).Rich) :
    ∃ (w : ℕ → Smooth H) (a : ℕ → RowItem K C ρ μ),
      (∀ i, (w i).val 0 = 0) ∧
      (∀ i, α/2 ≤ smoothPair (a i).a (w i)) ∧
      ∀ (n : ℕ) (c : ℕ → ℝ), (∀ i, |c i| ≤ 1) →
        LipschitzOnWith 2 (fun x => ∑ i ∈ Finset.range n, c i*(w i).val x) Q := by sorry
