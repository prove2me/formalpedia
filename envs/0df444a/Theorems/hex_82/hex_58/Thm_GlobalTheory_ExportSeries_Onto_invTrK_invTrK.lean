-- Prove2me | Theorems.hex_82.hex_58.Thm_GlobalTheory_ExportSeries_Onto_invTrK_invTrK
-- name    : GlobalTheory.ExportSeries.Onto.invTrK_invTrK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:12:21.887095+00:00
-- url     : https://prove2.me/theorems/8258622c-cdd6-53c0-8d1a-db393e934d6a
-- title:
--   Onto: inv Tr K inv Tr K
-- statement:
--   The Onto construction uses the inv Tr K inv Tr K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockHarmonicValueSpaceMapEqDualWeylModuleFunctio.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FockHarmonicValueSpaceMapEqDualWeylModuleFunctio.lean#L51-L53

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_61.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockMinorProductEqSignDualWeylExtremalVectorStatement
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_ab.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicValueSpaceMapEqDualWeylModuleFunctio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open MvPolynomial
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.Onto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {n : ℕ}

theorem GlobalTheory.ExportSeries.Onto.invTrK_invTrK (g : GLR D n) : invTrK (invTrK g) = g := by sorry
