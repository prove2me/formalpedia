-- Prove2me | Theorems.hex_9c.hex_72.Thm_GlobalTheory_RealWeil_inner_toLp_map_of_integral_norm_sq
-- name    : GlobalTheory.RealWeil.inner_toLp_map_of_integral_norm_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:26:25.069606+00:00
-- url     : https://prove2.me/theorems/9c727d54-f88e-5ede-81f1-cf37a1ee0d89
-- title:
--   Real Weil: inner to Lp map of integral norm sq
-- statement:
--   The Real Weil construction uses the inner to Lp map of integral norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsScalarOfCommuteSchrodingerOperators.lean#L30-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsScalarOfCommuteSchrodingerOperators.lean#L30-L46

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzTranslate
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivedActionIntertwinesOfGroupStatement
import Definitions.hex_a6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzEqGaussianOfFderivAddEqZeroStatement
import Definitions.hex_1f.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfOrthogonalSchrodingerGaussianStatement
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_ce.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarOfCommuteSchrodingerOperators
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex
open scoped SchwartzMap Matrix Real RealInnerProductSpace
open GlobalTheory GlobalTheory.RealWeil

theorem GlobalTheory.RealWeil.inner_toLp_map_of_integral_norm_sq : ∀ (l : Type) [Fintype l] (S : Sch l →ₗ[ℂ] Sch l),
    (∀ f, ∫ x, ‖S f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2) →
    ∀ f g, inner ℂ ((S f).toLp 2 volume) ((S g).toLp 2 volume) = inner ℂ (f.toLp 2 volume) (g.toLp 2 volume) := by sorry
