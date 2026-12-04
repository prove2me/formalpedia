-- Prove2me | Theorems.hex_bd.hex_b0.Thm_GlobalTheory_CMSkewUnit_cm_exists_skew
-- name    : GlobalTheory.CMSkewUnit.cm_exists_skew
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:11:17.740704+00:00
-- url     : https://prove2.me/theorems/bdb02d49-4f8b-5196-8705-58f3d785951d
-- title:
--   CMSkew Unit: cm exists skew
-- statement:
--   The CMSkew Unit construction uses the cm exists skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCmSkewElementUnitAtFinitePlace.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCmSkewElementUnitAtFinitePlace.lean#L29-L32

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCmSkewElementUnitAtFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CMSkewUnit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CMSkewUnit.cm_exists_skew (σ : E →ₐ[F] E) (h : IsCMExt F E σ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by sorry
