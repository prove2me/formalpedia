-- Prove2me | Theorems.hex_a9.hex_c6.Thm_GlobalTheory_CompanionTheory_AdmIwa_Gp_m_mem
-- name    : GlobalTheory.CompanionTheory.AdmIwa.Gp.m_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:09.062665+00:00
-- url     : https://prove2.me/theorems/a9c679fa-91f7-5475-86e0-e44132853110
-- title:
--   Gp: m mem
-- statement:
--   The Gp construction uses the m mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleOfLinearReductive.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleOfLinearReductive.lean#L33-L33

import Mathlib
import Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExpStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraAnalyticityStatement
import Definitions.hex_9f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPqStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraCharactersOfInputsStatement
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmIwa
open CompanionTheory.D.gk.admitted
variable {n : ℕ}
variable {G : Set (Matrix (Fin n) (Fin n) ℂ)}

theorem GlobalTheory.CompanionTheory.AdmIwa.Gp.m_mem (g : Gp G) : g.m ∈ G := by sorry
