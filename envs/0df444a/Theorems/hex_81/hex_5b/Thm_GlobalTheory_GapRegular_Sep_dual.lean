-- Prove2me | Theorems.hex_81.hex_5b.Thm_GlobalTheory_GapRegular_Sep_dual
-- name    : GlobalTheory.GapRegular.Sep.dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:16:38.583445+00:00
-- url     : https://prove2.me/theorems/815bde5c-2a45-517d-8431-a5e7e2aa7f32
-- title:
--   Sep: dual
-- statement:
--   The Sep construction uses the dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularWeightsOfGapTwo.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularWeightsOfGapTwo.lean#L16-L22

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_ce.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularWeightsOfGapTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.IndefR.Links GlobalTheory.SphPar
open scoped TensorProduct
open GlobalTheory GlobalTheory.GapRegular
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.GapRegular.Sep.dual {S : SPar} (h : Sep S) : Sep (dualPar S) := by sorry
