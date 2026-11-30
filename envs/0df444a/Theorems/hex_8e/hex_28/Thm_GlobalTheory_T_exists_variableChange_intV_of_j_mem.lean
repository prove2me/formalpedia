-- Prove2me | Theorems.hex_8e.hex_28.Thm_GlobalTheory_T_exists_variableChange_intV_of_j_mem
-- name    : GlobalTheory.T.exists_variableChange_intV_of_j_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:45:42.44402+00:00
-- url     : https://prove2.me/theorems/8e2833ac-3549-4626-b638-03097c58788b
-- title:
--   T: exists variable Change int V of j mem
-- statement:
--   The T construction uses the exists variable Change int V of j mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntVVariableChangeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntVVariableChangeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntVVariableChange
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntVVariableChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_variableChange_intV_of_j_mem : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (V : ValuationSubring ℂ) (u : ℂˣ), W.j ∈ V → V.valuation (u : ℂ) ^ 12 = V.valuation W.Δ → ∃ r s t : ℂ, IntV V ((⟨u, r, s, t⟩ : VariableChange ℂ) • W) := by sorry
