-- Prove2me | Theorems.hex_9d.hex_12.Thm_GlobalTheory_CMVal_IdealIdele_idl_top
-- name    : GlobalTheory.CMVal.IdealIdele.idl_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:15.729649+00:00
-- url     : https://prove2.me/theorems/9d126d4a-a936-4a07-8e2d-9145c095ba74
-- title:
--   Ideal Idele: idl top
-- statement:
--   The Ideal Idele construction uses the idl top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L19-L20

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.IdealIdele.idl_top : idl (⊤ : Ideal (𝓞 E)) = 1 := by sorry
