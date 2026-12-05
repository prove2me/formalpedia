-- Prove2me | Theorems.hex_96.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_RgHeA_integrable_star__28375a0c04f7
-- name    : P2M_GlobalTheory_CompanionTheory_RgHeA_integrable_star__28375a0c04f7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:43:29.66831+00:00
-- url     : https://prove2.me/theorems/96eb4d3f-1586-5d92-bc5d-848897a2491b
-- title:
--   P2 M Global Theory Companion Theory Rg He A integrable star  28375a0c04f7: P2 M Global Theory Companion Theory Rg He A integrable star  28375a0c04f7
-- statement:
--   The P2 M Global Theory Companion Theory Rg He A integrable star  28375a0c04f7 construction uses the P2 M Global Theory Companion Theory Rg He A integrable star  28375a0c04f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigOfLow.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigOfLow.lean#L17-L19

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_eb.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientOrthogonalityRelationStatement
import Definitions.hex_5c.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeMatrixCoefficientNormStatement
import Definitions.hex_bc.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeSchurOrthogonalityStatement
import Definitions.hex_3f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntertwinerAdjointStatement
import Definitions.hex_6b.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicVectorIntertwinerDeterminedStatement
import Definitions.hex_b7.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigOfLow
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods PositivityTheory.RgHe.A
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeA

theorem P2M_GlobalTheory_CompanionTheory_RgHeA_integrable_star__28375a0c04f7 {Γ : Type} [MeasurableSpace Γ] {ν : Measure Γ} {f : Γ → ℂ} (h : Integrable f ν) :
    Integrable (fun g => star (f g)) ν := by sorry

alias «GlobalTheory».«CompanionTheory».«RgHeA».«integrable_star'» := P2M_GlobalTheory_CompanionTheory_RgHeA_integrable_star__28375a0c04f7
