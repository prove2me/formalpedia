-- Prove2me | Theorems.hex_72.hex_d3.Thm_GlobalTheory_ThLoc_Alg_algTAll
-- name    : GlobalTheory.ThLoc.Alg.algTAll
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:46.427794+00:00
-- url     : https://prove2.me/theorems/72d37a02-13f1-551f-b4b2-3b2717a8dc56
-- title:
--   Alg: alg TAll
-- statement:
--   The Alg construction uses the alg TAll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/AlgTAll.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/AlgTAll.lean#L12-L26

import Mathlib
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Definitions.hex_e0.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_AlgTAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.Alg

theorem GlobalTheory.ThLoc.Alg.algTAll : Formalism.L2.KerInert.AlgTAll := by sorry
