-- Prove2me | Theorems.hex_61.hex_72.Thm_P2M_GlobalTheory_CommonQuot_snd_act__cd3126d7a9c4
-- name    : P2M_GlobalTheory_CommonQuot_snd_act__cd3126d7a9c4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:47:27.252487+00:00
-- url     : https://prove2.me/theorems/6172460c-39e5-510d-82a6-061c986ec928
-- title:
--   P2 M Global Theory Common Quot snd act  cd3126d7a9c4: P2 M Global Theory Common Quot snd act  cd3126d7a9c4
-- statement:
--   The P2 M Global Theory Common Quot snd act  cd3126d7a9c4 construction uses the P2 M Global Theory Common Quot snd act  cd3126d7a9c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L376-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L376-L377

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}

theorem P2M_GlobalTheory_CommonQuot_snd_act__cd3126d7a9c4 (M M' : GKMod p q) (Z : Mat p q) (x : (prodMod M M').V) :
    sndP M M' ((prodMod M M').act Z x) = M'.act Z (sndP M M' x) := by sorry

alias «GlobalTheory».«CommonQuot».«snd_act₂» := P2M_GlobalTheory_CommonQuot_snd_act__cd3126d7a9c4
