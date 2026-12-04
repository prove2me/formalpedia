-- Prove2me | Theorems.hex_b5.hex_55.Thm_GlobalTheory_PerfectCompl_trace_nondeg
-- name    : GlobalTheory.PerfectCompl.trace_nondeg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:35:41.88448+00:00
-- url     : https://prove2.me/theorems/b5555c89-2642-5aec-9c06-2cbe77d72ec8
-- title:
--   Perfect Compl: trace nondeg
-- statement:
--   The Perfect Compl construction uses the trace nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean#L87-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalDualComplementSandwich.lean#L87-L98

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerfectCompl
open GlobalTheory.MixModel
variable {D : D7}

theorem GlobalTheory.PerfectCompl.trace_nondeg (z : AE D) (h : ∀ w : AE D, Algebra.trace (AF D.host.F) (AE D) (w * z) = 0) : z = 0 := by sorry
