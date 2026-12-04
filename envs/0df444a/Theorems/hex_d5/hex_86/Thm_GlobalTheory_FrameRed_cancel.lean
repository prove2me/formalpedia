-- Prove2me | Theorems.hex_d5.hex_86.Thm_GlobalTheory_FrameRed_cancel
-- name    : GlobalTheory.FrameRed.cancel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:06:56.277883+00:00
-- url     : https://prove2.me/theorems/d58644f3-575d-5a63-85d1-cf73d249e862
-- title:
--   Frame Red: cancel
-- statement:
--   The Frame Red construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameMatrixMovedHomIntegralReduction.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameMatrixMovedHomIntegralReduction.lean#L43-L47

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameRed
variable {R k : Type} [CommRing R] [CommRing k] {b a : ℕ}

theorem GlobalTheory.FrameRed.cancel (Z : GL (Fin b) R) (Y : GL (Fin a) R) (N : Matrix (Fin b) (Fin a) R) :
    Z.val * ((Z⁻¹).val * N * Y.val) * (Y⁻¹).val = N := by sorry
