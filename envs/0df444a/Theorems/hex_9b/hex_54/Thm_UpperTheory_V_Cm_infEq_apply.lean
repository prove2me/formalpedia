-- Prove2me | Theorems.hex_9b.hex_54.Thm_UpperTheory_V_Cm_infEq_apply
-- name    : UpperTheory.V.Cm.infEq_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:54.619354+00:00
-- url     : https://prove2.me/theorems/9b54d2e9-06d6-56b3-b4ca-ffbc1727baba
-- title:
--   Cm: inf Eq apply
-- statement:
--   The Cm construction uses the inf Eq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean#L15-L16

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E}
omit [NumberField E]

theorem UpperTheory.V.Cm.infEq_apply (x : Cinf E) (w : InfinitePlace E) :
    infEq E x w = (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm (x w) := by sorry
