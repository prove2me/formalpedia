-- Prove2me | Theorems.hex_68.hex_5a.Thm_GlobalTheory_NormOneChar_exists_involution
-- name    : GlobalTheory.NormOneChar.exists_involution
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:58:26.120138+00:00
-- url     : https://prove2.me/theorems/685aaccc-1ca4-5cfb-bc49-bc5081d5a769
-- title:
--   Norm One Char: exists involution
-- statement:
--   The Norm One Char construction uses the exists involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowClassNumberIntegral.lean#L281-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PowClassNumberIntegral.lean#L281-L322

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
variable {F E} (c : E ≃ₐ[F] E)

theorem GlobalTheory.NormOneChar.exists_involution (hc : ∀ (φ : E →+* ℂ) (y : E), φ (c y) = starRingEnd ℂ (φ y)) (g p : ℕ)
    (hg : 2 < g) (hp : 2 < p) (h : Nat.Coprime g p) :
    ∃ x : (RA F E)ˣ, x * x = 1 ∧ x ∈ congOne c g ∧ x ∉ ratOne c ⊔ congOne c (g * p) := by sorry
