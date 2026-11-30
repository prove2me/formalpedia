-- Prove2me | Theorems.hex_9b.hex_fe.Thm_GroundTheory_Automorphic_Adele2_mixedPairing2_single_left
-- name    : GroundTheory.Automorphic.Adele2.mixedPairing2_single_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T00:55:43.017103+00:00
-- url     : https://prove2.me/theorems/9bfedbf4-80a3-4e7e-b3af-29e24fb76549
-- title:
--   Adele2: mixed Pairing2 single left
-- statement:
--   The Adele2 construction uses the mixed Pairing2 single left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/SummableNormIffAndTsumEqCoset2.lean#L245-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/SummableNormIffAndTsumEqCoset2.lean#L245-L248

import Mathlib
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Module Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.mixedPairing2_single_left (i : Fin 2) (x : mixedSpace K) (y : Fin 2 → mixedSpace K) :
    mixedPairing2 K (Pi.single i x) y = mixedTraceForm K x (y i) := by sorry
