-- Prove2me | Theorems.hex_7a.hex_9d.Thm_GlobalTheory_NormOneChar_exists_idem_at
-- name    : GlobalTheory.NormOneChar.exists_idem_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:22.386127+00:00
-- url     : https://prove2.me/theorems/7a9debbc-c5be-5496-ab81-3dba22a1fd93
-- title:
--   Norm One Char: exists idem at
-- statement:
--   The Norm One Char construction uses the exists idem at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowClassNumberIntegral.lean#L159-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowClassNumberIntegral.lean#L159-L175

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsContinuousCircleCharExtension
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormOneChar
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.CharFin
open scoped TensorProduct nonZeroDivisors
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.NormOneChar.exists_idem_at (g p : ℕ) (h : Nat.Coprime g p) : ∃ a : FiniteAdeleRing (𝓞 F) F,
    ∃ f ∈ hatRing F E, ∃ f' ∈ hatRing F E, a * a = a ∧
      1 - a ⊗ₜ[F] (1 : E) = (p : RA F E) * f ∧ a ⊗ₜ[F] (1 : E) = (g : RA F E) * f' := by sorry
