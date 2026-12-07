-- Prove2me | Theorems.hex_87.hex_b0.Thm_GlobalTheory_UnipConj_MulLaw_fA_mulVec_left
-- name    : GlobalTheory.UnipConj.MulLaw.fA_mulVec_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:02.461476+00:00
-- url     : https://prove2.me/theorems/87b0f5e3-12a1-58fb-a136-ee9520fc423d
-- title:
--   Mul Law: f A mul Vec left
-- statement:
--   The Mul Law construction uses the f A mul Vec left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoACoCMul.lean#L21-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_3f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoACoCMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipConj GlobalTheory.UnipConj.MulLaw
open Matrix GlobalTheory.ThK.UnipDom GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipConj.MulLaw.fA_mulVec_left (σ : E →ₐ[F] E) {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (J : Matrix (Fin n) (Fin n) E) (M : Matrix (Fin n) κ (AE F E)) (u : κ → AE F E) (w : Fin n → AE F E) :
    fA σ J (M *ᵥ u) w = ∑ k, u k * fA σ J (M *ᵥ Pi.single k (1 : AE F E)) w := by sorry
