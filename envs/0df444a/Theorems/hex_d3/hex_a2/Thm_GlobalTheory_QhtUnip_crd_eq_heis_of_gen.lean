-- Prove2me | Theorems.hex_d3.hex_a2.Thm_GlobalTheory_QhtUnip_crd_eq_heis_of_gen
-- name    : GlobalTheory.QhtUnip.crd_eq_heis_of_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:05:00.504635+00:00
-- url     : https://prove2.me/theorems/d3a2261d-913c-5042-992f-0cd3aa4809b6
-- title:
--   Qht Unip: crd eq heis of gen
-- statement:
--   The Qht Unip construction uses the crd eq heis of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordsHeisenberg.lean#L44-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordsHeisenberg.lean#L44-L87

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeisStatement
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsMultiplicativeConjugationStatement
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordsHeisenberg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.QhtUnip.crd_eq_heis_of_gen (σ : E →ₐ[F] E) (hσ : ∀ e, σ (σ e) = e) {m : ℕ} {J : Matrix (Fin (m + 2)) (Fin (m + 2)) E}
    (J₁ : Matrix (Fin m) (Fin m) E) (H : Plane E (m + 2) m) (hP : IsUnit (basQ H).det)
    (u : UA σ J)
    (hU : (crd H u)ᵀ * (gI J₁).map (inclR (F := F) (AF F)) * (crd H u).map (cA σ) = (gI J₁).map (inclR (F := F) (AF F)))
    (hx : mat u *ᵥ incV F H.x = incV F H.x)
    (hι : ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x) :
    ∃ (a w : Fin m → AE F E) (α : AE F E), crd H u = Heisenberg₂ a w α := by sorry
