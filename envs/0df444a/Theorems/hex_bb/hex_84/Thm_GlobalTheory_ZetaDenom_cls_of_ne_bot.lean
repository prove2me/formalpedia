-- Prove2me | Theorems.hex_bb.hex_84.Thm_GlobalTheory_ZetaDenom_cls_of_ne_bot
-- name    : GlobalTheory.ZetaDenom.cls_of_ne_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:17:38.479655+00:00
-- url     : https://prove2.me/theorems/bb84a633-5835-5879-ba1e-5880b5d93114
-- title:
--   Zeta Denom: cls of ne bot
-- statement:
--   The Zeta Denom construction uses the cls of ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateWideInd.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateWideInd.lean#L19-L21

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ZetaDenom
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ZetaDenom.cls_of_ne_bot {I : Ideal (𝓞 F)} (h : I ≠ ⊥) :
    cls I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ := by sorry
