-- Prove2me | Theorems.hex_b2.hex_f7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdjointIsotropicDecomposition_isIsoSplit_three
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isIsoSplit_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:21:39.964551+00:00
-- url     : https://prove2.me/theorems/b2f7c24a-ad76-5958-83d5-37b34e0c8b49
-- title:
--   Adjoint Isotropic Decomposition: is Iso Split three
-- statement:
--   The Adjoint Isotropic Decomposition construction uses the is Iso Split three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/AdjointIsotropicDecomposition.lean#L91-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/AdjointIsotropicDecomposition.lean#L91-L116

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isIsoSplit_three (D : D7) :
    IsIsoSplit (spaceThree D) (spaceOne D) (r := 1)
      (Matrix.of fun (i : Fin 3) _ => (![1, 1, 0] : Fin 3 → D.host.E) i)
      (Matrix.of fun (i : Fin 3) _ => (![0, 0, 1] : Fin 3 → D.host.E) i) := by sorry
