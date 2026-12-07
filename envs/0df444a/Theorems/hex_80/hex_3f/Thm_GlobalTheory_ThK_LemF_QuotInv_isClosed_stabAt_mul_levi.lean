-- Prove2me | Theorems.hex_80.hex_3f.Thm_GlobalTheory_ThK_LemF_QuotInv_isClosed_stabAt_mul_levi
-- name    : GlobalTheory.ThK.LemF.QuotInv.isClosed_stabAt_mul_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:24:33.789538+00:00
-- url     : https://prove2.me/theorems/803f840b-7aca-5d18-b9d4-e336cec471d3
-- title:
--   Quot Inv: is Closed stab At mul levi
-- statement:
--   The Quot Inv construction uses the is Closed stab At mul levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalMeasurable.lean#L31-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingLocalMeasurable.lean#L31-L106

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {R : Type} [Zero R] {n : ℕ}

theorem GlobalTheory.ThK.LemF.QuotInv.isClosed_stabAt_mul_levi (X : Spc F E n) (ev : AF F → R) (x : Fin n → E)
    (m₀ : idelesAt E ev →* UAtSub σ X ev) (hm : ∀ t, mat (m₀ t).1 *ᵥ incV F x = (t.1 : AE F E) • incV F x) :
    IsClosed {g : UAtSub σ X ev | ∃ q ∈ stabAt σ X ev x, ∃ t, g = q * m₀ t} := by sorry
