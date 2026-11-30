-- Prove2me | Theorems.hex_5d.hex_60.Thm_GlobalTheory_T_torsion_of_localization_flat
-- name    : GlobalTheory.T.torsion_of_localization_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:39:51.362305+00:00
-- url     : https://prove2.me/theorems/5d60f50f-b43e-4eeb-bc7a-6c960b5edd62
-- title:
--   T: torsion of localization flat
-- statement:
--   The T construction uses the torsion of localization flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionOfLocalizationFlatStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionOfLocalizationFlatStatement.lean#L6-L9

import Mathlib
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOfLocalizationFlat
import Mathlib
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOfLocalizationFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.torsion_of_localization_flat : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) →
  ∀ (I : Ideal A) (y : TensorProduct A I M), I.subtype.rTensor M y = 0 → ∃ k : ℕ, f ^ k • y = 0 := by sorry
