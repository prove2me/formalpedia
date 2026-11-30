-- Prove2me | Theorems.hex_d6.hex_5d.Thm_GlobalTheory_SnMass_hOf_isHermitian
-- name    : GlobalTheory.SnMass.hOf_isHermitian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:02.388815+00:00
-- url     : https://prove2.me/theorems/d65dba4f-d061-441b-b1c6-7e7eec58e47c
-- title:
--   Sn Mass: h Of is Hermitian
-- statement:
--   The Sn Mass construction uses the h Of is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MemConfTOfDetNeZero.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MemConfTOfDetNeZero.lean#L20-L25

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_54.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Partners
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrameLats
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass

theorem GlobalTheory.SnMass.hOf_isHermitian {a : ℕ} (t : HCo a) : (hOf t).IsHermitian := by sorry
