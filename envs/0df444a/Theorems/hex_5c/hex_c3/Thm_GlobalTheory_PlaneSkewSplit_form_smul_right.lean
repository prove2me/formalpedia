-- Prove2me | Theorems.hex_5c.hex_c3.Thm_GlobalTheory_PlaneSkewSplit_form_smul_right
-- name    : GlobalTheory.PlaneSkewSplit.form_smul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:11:42.088824+00:00
-- url     : https://prove2.me/theorems/5cc3cadb-845d-51c6-b2ca-65a9ad7b8127
-- title:
--   Plane Skew Split: form smul right
-- statement:
--   The Plane Skew Split construction uses the form smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewHermitianLatticeSplitsHyperbolicPlan.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualSkewHermitianLatticeSplitsHyperbolicPlan.lean#L31-L35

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

theorem GlobalTheory.PlaneSkewSplit.form_smul_right (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a : E) (x y : Fin n → E) :
    form σ J x (a • y) = σ a * form σ J x y := by sorry
