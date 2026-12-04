-- Prove2me | Theorems.hex_72.hex_94.Thm_GlobalTheory_MoveCompare_cBof_pos
-- name    : GlobalTheory.MoveCompare.cBof_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:28:17.501178+00:00
-- url     : https://prove2.me/theorems/72940893-c724-5885-9ea3-afb3afb38494
-- title:
--   Move Compare: c Bof pos
-- statement:
--   The Move Compare construction uses the c Bof pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StepBoxIffStepSuppDeg.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StepBoxIffStepSuppDeg.lean#L144-L148

import Mathlib
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_d4.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MovementLaw
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StepBoxIffStepSuppDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MoveCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.MoveCompare.cBof_pos {X : Fields} {Pr : Primes X} (hP : Pr.Ok) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (u : Pr.Word) : 0 < cBof sel mu cst u := by sorry
