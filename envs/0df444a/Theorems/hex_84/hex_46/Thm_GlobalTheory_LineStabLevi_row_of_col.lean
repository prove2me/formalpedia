-- Prove2me | Theorems.hex_84.hex_46.Thm_GlobalTheory_LineStabLevi_row_of_col
-- name    : GlobalTheory.LineStabLevi.row_of_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:30.369936+00:00
-- url     : https://prove2.me/theorems/84460b06-f5b0-51b5-bb81-91bce5b433ac
-- title:
--   Line Stab Levi: row of col
-- statement:
--   The Line Stab Levi construction uses the row of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L190-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicLineScalarCharacter.lean#L190-L218

import Mathlib
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacter
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LineStabLevi
open GlobalTheory.PlaneLeviExt GlobalTheory.PlaneLeviAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H : Plane E d d₁}

theorem GlobalTheory.LineStabLevi.row_of_col (σ : E →ₐ[F] E) (hσ : ∀ z, σ (σ z) = z) (J₁ : Matrix (Fin d₁) (Fin d₁) E)
    (Q : Matrix (Fin d₁ ⊕ Fin 2) (Fin d₁ ⊕ Fin 2) (AE F E))
    (hQ : Qᵀ * incM F (Matrix.fromBlocks J₁ 0 0 hypH) * Q.map (cA σ) = incM F (Matrix.fromBlocks J₁ 0 0 hypH))
    (c : (AE F E)ˣ) (hc : Q *ᵥ Pi.single (Sum.inr 0) 1 = c.1 • Pi.single (Sum.inr 0) 1) (j : Fin d₁ ⊕ Fin 2) :
    Q (Sum.inr 1) j = cA σ (c⁻¹).1 * (Pi.single (Sum.inr 1) 1 : Fin d₁ ⊕ Fin 2 → AE F E) j := by sorry
