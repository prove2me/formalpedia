-- Prove2me | Theorems.hex_6f.hex_35.Thm_GlobalTheory_RealLift_QuadFock_cv_false
-- name    : GlobalTheory.RealLift.QuadFock.cv_false
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:24:58.540638+00:00
-- url     : https://prove2.me/theorems/6f35d521-90d6-5364-a58d-c09ebdaa4efe
-- title:
--   Quad Fock: cv false
-- statement:
--   The Quad Fock construction uses the cv false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L165-L167

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.QuadFock
variable {P Q R S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.RealLift.QuadFock.cv_false (w : ι) (a : Ix P Q) (b : Ix R S) :
    cv (w, a, b, false) = (Pi.single w (Matrix.single a b (1 : ℂ)) : ι → Matrix (Ix P Q) (Ix R S) ℂ) := by sorry
