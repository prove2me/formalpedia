-- Prove2me | Theorems.hex_8b.hex_40.Thm_GlobalTheory_PDivGroup_surjective_of_cotangentPullback_surjective_nilAug
-- name    : GlobalTheory.PDivGroup.surjective_of_cotangentPullback_surjective_nilAug
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:24:02.723727+00:00
-- url     : https://prove2.me/theorems/8b40da7b-f903-535f-99c9-7b78a1ea626f
-- title:
--   PDiv Group: surjective of cotangent Pullback surjective nil Aug
-- statement:
--   The PDiv Group construction uses the surjective of cotangent Pullback surjective nil Aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppSurjectiveOfOmegaMapSurjectiveConnected.lean#L9-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppSurjectiveOfOmegaMapSurjectiveConnected.lean#L9-L109

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_77.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSurjectiveOfOmegaMapSurjectiveConnected
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.surjective_of_cotangentPullback_surjective_nilAug {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] [Module.Finite k A] (f : B →ₐc[k] A)
    (hA : ∀ a ∈ augIdeal k A, IsNilpotent a) (hf : Function.Surjective (cotMap f)) :
    Function.Surjective f := by sorry
