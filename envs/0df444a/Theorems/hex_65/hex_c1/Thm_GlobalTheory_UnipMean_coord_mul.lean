-- Prove2me | Theorems.hex_65.hex_c1.Thm_GlobalTheory_UnipMean_coord_mul
-- name    : GlobalTheory.UnipMean.coord_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:01.108191+00:00
-- url     : https://prove2.me/theorems/65c177ca-578a-514d-88a6-2d9d80997c7b
-- title:
--   Unip Mean: coord mul
-- statement:
--   The Unip Mean construction uses the coord mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalMeanEqVolumeMulRationalMean.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentRadicalMeanEqVolumeMulRationalMean.lean#L157-L169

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

theorem GlobalTheory.UnipMean.coord_mul (V : HSp D) {r s k : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E)
    (M : Matrix (Fin s) (Fin V.rank) D.host.E) (B : Matrix (Fin V.rank) (Fin k) D.host.E)
    (hB : adj D C * V.gram * B = 0) (x y : NI V C) :
    coord V M B ((x * y : NI V C) : GA D V) = coord V M B x + coord V M B y := by sorry
