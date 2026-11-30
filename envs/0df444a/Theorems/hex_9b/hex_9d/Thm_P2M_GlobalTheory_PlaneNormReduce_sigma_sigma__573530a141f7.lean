-- Prove2me | Theorems.hex_9b.hex_9d.Thm_P2M_GlobalTheory_PlaneNormReduce_sigma_sigma__573530a141f7
-- name    : P2M_GlobalTheory_PlaneNormReduce_sigma_sigma__573530a141f7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:59.970108+00:00
-- url     : https://prove2.me/theorems/9b9df087-458c-564b-a827-7a535e264b47
-- title:
--   P2 M Global Theory Plane Norm Reduce sigma sigma  573530a141f7: P2 M Global Theory Plane Norm Reduce sigma sigma  573530a141f7
-- statement:
--   The P2 M Global Theory Plane Norm Reduce sigma sigma  573530a141f7 construction uses the P2 M Global Theory Plane Norm Reduce sigma sigma  573530a141f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetPlaneReduction.lean#L45-L49

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_9e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetPlaneReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaneNormReduce

theorem P2M_GlobalTheory_PlaneNormReduce_sigma_sigma__573530a141f7 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry

alias «GlobalTheory».«PlaneNormReduce».«sigma_sigma'» := P2M_GlobalTheory_PlaneNormReduce_sigma_sigma__573530a141f7
