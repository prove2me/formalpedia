-- Prove2me | Theorems.hex_57.hex_32.Thm_OAI_KervaireBoundary_planar_boundary
-- name    : OAI.KervaireBoundary.planar_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:52:36.871367+00:00
-- url     : https://prove2.me/theorems/5732a3b5-172a-48db-b7ad-6ff8b1a638c8
-- title:
--   Boundary holonomies of a planar relator diagram
-- statement:
--   Let $A$ be a group, $I,K$ nonempty finite sets, $\rho$ a permutation of $I$, $a:I\to A$, and $s:I\to\{1,-1\}$ with $\sum_is_i=\pm1$. Slots are $(K\sqcup K)\times I$: a disk number in $K$, a kind (positive or negative) and a position in $I$. The traversal sign of a slot $(k,i)$ is $s_i$ on a positive disk and $-s_i$ on a negative disk. The disk successor $\sigma$ on slots moves positive slots by $\rho$ and negative slots by $\rho^{-1}$ in the position. The slot labels are $\ell(k^+,i)=a_i^{-1}$ and $\ell(k^-,i)=a_{\rho^{-1}i}$. Let $\theta$ be an involution of the slots reversing traversal signs, such that any slot reaches any other by steps $\sigma$ and $\theta$. Index the cycles of $\sigma\theta$ by a finite set $Z$, with coordinates $e(z,i)$ for $i\in\mathbb Z/(n_z+1)$, and assume $|Z|+2|K|=2+|I||K|$. Let
--   $$
--   c_z=\ell(\theta e(z,n_z))\cdots\ell(\theta e(z,1))\,\ell(\theta e(z,0)).
--   $$
--   If $c_z=1$ for every $z\ne z_0$, then $c_{z_0}=1$.
--
--   The equation on $|Z|$ is Euler's formula for a connected planar diagram. The statement is the analytic step: trivial holonomy around all but one boundary cycle forces it around the last.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/BoundaryFlow.lean#L266-L325

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree
import Definitions.hex_d7.hex_21.Def_OAI_GroupTheory_Kervaire_CurrentExistence
import Definitions.hex_58.hex_ef.Def_OAI_GroupTheory_Kervaire_SignedIncidence
import Definitions.hex_ce.hex_1b.Def_OAI_GroupTheory_Kervaire_FixedSpaces
import Definitions.hex_09.hex_72.Def_OAI_GroupTheory_Kervaire_Traversal
import Definitions.hex_07.hex_1b.Def_OAI_GroupTheory_Kervaire_BoundaryFlow

open OAI OAI.KervaireBoundary
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix
open KervaireCycle KervaireSpectral KervaireMatrix KervaireRegular KervaireMixing KervaireTraversal
open scoped Classical
attribute [local instance] OAI.KervaireBoundary.instDecidableEqSlot_1
variable {I K Z A : Type*} [Fintype I] [Fintype K] [Fintype Z] [Group A]
  [Nonempty I] [Nonempty K]

theorem OAI.KervaireBoundary.planar_boundary
    (ρ : Equiv.Perm I) (a : I → A) (s : I → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hsum : (∑ i, s i) = 1 ∨ (∑ i, s i) = -1)
    (θ : Equiv.Perm (Slot I K)) (hθ : ∀ d, θ (θ d) = d)
    (hop : ∀ d, traversalSign s (θ d) = -traversalSign s d)
    (n : Z → ℕ) (e : (Σ z, Fin (n z+1)) ≃ Slot I K)
    (he : ∀ z i, ((successor (K := K) ρ : Equiv.Perm (Slot I K)) * θ) (e ⟨z,i⟩) = e ⟨z,finRotate (n z+1) i⟩)
    (hconn : ∀ d f, Relation.ReflTransGen (fun d f => f = successor ρ d ∨ f = θ d) d f)
    (hEuler : Fintype.card Z + 2*Fintype.card K = 2+Fintype.card I*Fintype.card K)
    (z₀ : Z)
    (hc : ∀ z, z ≠ z₀ → orbitWeight (finRotate (n z+1))
      (fun i ↦ labels ρ a (θ (e ⟨z,i⟩))) (n z+1) 0 = 1) :
    orbitWeight (finRotate (n z₀+1))
      (fun i ↦ labels ρ a (θ (e ⟨z₀,i⟩))) (n z₀+1) 0 = 1 := by sorry
