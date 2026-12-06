-- Prove2me | Theorems.hex_c9.hex_08.Thm_GlobalTheory_UnipMean_topology_NI
-- name    : GlobalTheory.UnipMean.topology_NI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:53.756621+00:00
-- url     : https://prove2.me/theorems/c9088f91-590e-5fd2-81e3-0c14b16c3507
-- title:
--   Unip Mean: topology NI
-- statement:
--   The Unip Mean construction uses the topology NI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalMeanEqVolumeMulRationalMean.lean#L20-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalMeanEqVolumeMulRationalMean.lean#L20-L42

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7}

theorem GlobalTheory.UnipMean.topology_NI (V : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) (hC : IsIsoFrame V C) :
    LocallyCompactSpace (NI V C) ∧ SecondCountableTopology (NI V C) ∧ BorelSpace (NI V C) ∧
    IsTopologicalGroup (NI V C) ∧ Countable (NIQ V C) ∧
    ∃ K : Set (NI V C), IsCompact K ∧ ∀ n, ∃ γ ∈ NIQ V C, ∃ k ∈ K, n = γ * k := by sorry
