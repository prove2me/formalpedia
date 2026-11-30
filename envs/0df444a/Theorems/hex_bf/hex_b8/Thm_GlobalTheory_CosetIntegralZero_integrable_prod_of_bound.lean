-- Prove2me | Theorems.hex_bf.hex_b8.Thm_GlobalTheory_CosetIntegralZero_integrable_prod_of_bound
-- name    : GlobalTheory.CosetIntegralZero.integrable_prod_of_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:25:21.477356+00:00
-- url     : https://prove2.me/theorems/bfb8910d-ff74-5ca7-b7fe-3d658b1e78ad
-- title:
--   Coset Integral Zero: integrable prod of bound
-- statement:
--   The Coset Integral Zero construction uses the integrable prod of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralMulEqZeroOfCosetIntegralEqZero.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralMulEqZeroOfCosetIntegralEqZero.lean#L53-L73

import Mathlib
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Definitions.hex_da.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology Set Filter
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CosetIntegralZero
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

theorem GlobalTheory.CosetIntegralZero.integrable_prod_of_bound [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [SecondCountableTopology G]
    (H : Subgroup G) (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {P : H × G → ℂ} (hP : Continuous P) {C : ℝ} (hC : ∀ z, ‖P z‖ ≤ C) {S : Set H} {M : Set G}
    (hS : IsCompact S) (hM : IsCompact M) (hPS : ∀ u g, P (u, g) ≠ 0 → u ∈ S ∧ g ∈ M)
    {w : G → ℂ} (hw : LocallyIntegrable w μ) :
    Integrable (fun z : H × G => P z * w z.2) (ν.prod μ) := by sorry
