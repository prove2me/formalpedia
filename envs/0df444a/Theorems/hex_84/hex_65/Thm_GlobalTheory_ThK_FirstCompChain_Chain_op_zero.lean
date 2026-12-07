-- Prove2me | Theorems.hex_84.hex_65.Thm_GlobalTheory_ThK_FirstCompChain_Chain_op_zero
-- name    : GlobalTheory.ThK.FirstCompChain.Chain.op_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:38.076291+00:00
-- url     : https://prove2.me/theorems/846589f2-a984-5f5b-aeb0-0afa62e9763d
-- title:
--   Chain: op zero
-- statement:
--   The Chain construction uses the op zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftZero.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftZero.lean#L75-L75

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FirstCompChain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.ThK.FirstCompChain.Chain
variable {d d₁ : ℕ} {W : Spc F E d} {H' : Plane E d d₁} {sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j)}
  {pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))}

theorem GlobalTheory.ThK.FirstCompChain.Chain.op_zero (C : Chain σ W H' sp pl) (G : UA σ W.J → ℂ) : C.op 0 G = C.s0.op G := by sorry
