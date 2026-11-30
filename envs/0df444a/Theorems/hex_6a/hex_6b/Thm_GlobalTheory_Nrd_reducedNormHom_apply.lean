-- Prove2me | Theorems.hex_6a.hex_6b.Thm_GlobalTheory_Nrd_reducedNormHom_apply
-- name    : GlobalTheory.Nrd.reducedNormHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:39.775134+00:00
-- url     : https://prove2.me/theorems/6a6b3479-dd44-58ad-ba29-695fb9d206cf
-- title:
--   Nrd: reduced Norm Hom apply
-- statement:
--   The Nrd construction uses the reduced Norm Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedNormOfReducedNorm.lean#L211-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedNormOfReducedNorm.lean#L211-L211

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_5a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGenMatIsHomogeneous
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormOfReducedNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nrd
open scoped TensorProduct
variable {F C : Type} [Field F] [Ring C] [Algebra F C] [FiniteDimensional F C]
    [Algebra.IsCentral F C] [IsSimpleRing C]

theorem GlobalTheory.Nrd.reducedNormHom_apply (x : C) : reducedNormHom F C x = reducedNorm F C x := by sorry

attribute [defeq] GlobalTheory.Nrd.reducedNormHom_apply
