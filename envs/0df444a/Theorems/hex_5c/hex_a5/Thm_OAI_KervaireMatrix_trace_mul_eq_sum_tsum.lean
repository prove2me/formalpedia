-- Prove2me | Theorems.hex_5c.hex_a5.Thm_OAI_KervaireMatrix_trace_mul_eq_sum_tsum
-- name    : OAI.KervaireMatrix.trace_mul_eq_sum_tsum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T17:57:57.532191+00:00
-- url     : https://prove2.me/theorems/5ca59125-9f2f-4ebd-b9b4-2c54dd2e7a54
-- title:
--   Matrix coefficients of the trace of a product
-- statement:
--   Let $A$ be a group, $\ell^2(D\times A)$ the direct sum of $|D|$ copies of $\ell^2(A)$ for a finite set $D$, and call an operator equivariant if it commutes with the diagonal right translations $\delta_{(i,x)}\mapsto\delta_{(i,xa^{-1})}$. The trace is $\mathrm{Tr}(T)=\sum_{i\in D}\langle\delta_{(i,1)},T\delta_{(i,1)}\rangle$. If $S$ is equivariant, then for every bounded $T$,
--   $$
--   \mathrm{Tr}(ST)=\sum_{i,j\in D}\ \sum_{x\in A}S\delta_{(j,1)}(i,x^{-1})\;T\delta_{(i,1)}(j,x).
--   $$
--
--   The inner sum over the possibly uncountable group converges absolutely.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/MatrixTrace.lean#L92-L109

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

open OAI OAI.KervaireMatrix
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open KervaireRegular
variable {D A : Type*} [Group A]
variable [Fintype D]

theorem OAI.KervaireMatrix.trace_mul_eq_sum_tsum {S T : Operator D A} (hS : InCommutant S) :
    trace (S*T) = ∑ i : D, ∑ j : D, ∑' x : A,
      S (delta (j,1)) (i,x⁻¹) * T (delta (i,1)) (j,x) := by sorry
