-- Prove2me | Theorems.hex_9b.hex_8f.Thm_GlobalTheory_PlaneSkewSplit_form_add_right
-- name    : GlobalTheory.PlaneSkewSplit.form_add_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:12:41.297065+00:00
-- url     : https://prove2.me/theorems/9b8fb9e1-5577-5e9d-8f5f-cd4ee8457260
-- title:
--   Plane Skew Split: form add right
-- statement:
--   The Plane Skew Split construction uses the form add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewHermitianLatticeSplitsHyperbolicPlan.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewHermitianLatticeSplitsHyperbolicPlan.lean#L25-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewHermitianLatticeSplitsHyperbolicPlan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewSplit
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.PlaneSkewSplit.form_add_right (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y y' : Fin n → E) :
    form σ J x (y + y') = form σ J x y + form σ J x y' := by sorry
