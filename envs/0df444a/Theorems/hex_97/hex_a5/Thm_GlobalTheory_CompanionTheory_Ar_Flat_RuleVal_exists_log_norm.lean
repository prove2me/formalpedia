-- Prove2me | Theorems.hex_97.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleVal_exists_log_norm
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.exists_log_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:25:40.673064+00:00
-- url     : https://prove2.me/theorems/97a5a2a5-e947-5cbf-9410-c38b4c80ce3b
-- title:
--   Rule Val: exists log norm
-- statement:
--   The Rule Val construction uses the exists log norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsEigFrameOfFrPt.lean#L90-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsEigFrameOfFrPt.lean#L90-L105

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_b5.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsEigFrameOfFrPt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.RuleVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
variable (T : Formalism.L2.Pj.CDVR)

theorem GlobalTheory.CompanionTheory.Ar.Flat.RuleVal.exists_log_norm {C : Type} [NormedField C] (j : T.Fr →+* C)
    (hj : ∀ a : T.Fr, ‖j a‖ ≤ 1 ↔ a ∈ (algebraMap T.V T.Fr).range) :
    ∃ ρ : ℝ, ρ < 0 ∧ ∀ x : T.Fr, x ≠ 0 → Real.log ‖j x‖ = Formalism.L2.Pj.vV T.V x * ρ := by sorry
