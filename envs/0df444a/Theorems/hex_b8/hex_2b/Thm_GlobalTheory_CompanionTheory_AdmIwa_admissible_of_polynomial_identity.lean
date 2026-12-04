-- Prove2me | Theorems.hex_b8.hex_2b.Thm_GlobalTheory_CompanionTheory_AdmIwa_admissible_of_polynomial_identity
-- name    : GlobalTheory.CompanionTheory.AdmIwa.admissible_of_polynomial_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:30:40.745463+00:00
-- url     : https://prove2.me/theorems/b82b1c31-b4f8-5fb9-bac2-a320a79fa045
-- title:
--   Adm Iwa: admissible of polynomial identity
-- statement:
--   The Adm Iwa construction uses the admissible of polynomial identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleOfLinearReductive.lean#L147-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleOfLinearReductive.lean#L147-L194

import Mathlib
import Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExpStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraAnalyticityStatement
import Definitions.hex_9f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPqStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraCharactersOfInputsStatement
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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
variable [hG : Fact (GlobalTheory.LinRed.IsLinRed G)]
omit hG

theorem GlobalTheory.CompanionTheory.AdmIwa.admissible_of_polynomial_identity (h1 : FinOfPI) (h2 : GoodPI) (h3 : Transfer) (h4 : ExistsAvg)
    (hLR : GlobalTheory.LinRed.IsLinRed G) (h5 : PositivityTheory.Tls2.Iua.IwaOn G) : PositivityTheory.Tls2.Iua.AdmG G := by sorry
