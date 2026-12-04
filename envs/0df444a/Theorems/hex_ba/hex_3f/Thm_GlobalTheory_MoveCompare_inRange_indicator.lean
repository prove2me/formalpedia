-- Prove2me | Theorems.hex_ba.hex_3f.Thm_GlobalTheory_MoveCompare_inRange_indicator
-- name    : GlobalTheory.MoveCompare.inRange_indicator
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:20.097222+00:00
-- url     : https://prove2.me/theorems/ba3f3b5b-8d48-5edb-afe5-53fcf75a3029
-- title:
--   Move Compare: in Range indicator
-- statement:
--   The Move Compare construction uses the in Range indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StepBoxIffStepSuppDeg.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StepBoxIffStepSuppDeg.lean#L25-L33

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Classical

theorem GlobalTheory.MoveCompare.inRange_indicator (K : Type) [Field K] {a b : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E))) (cA cB : ℕ)
    (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) :
    MovementLaw.InRangeOf S cA cB N N' (fun x => if x ∈ divLat cA (homAt S N N') then (1 : K) else 0) := by sorry
