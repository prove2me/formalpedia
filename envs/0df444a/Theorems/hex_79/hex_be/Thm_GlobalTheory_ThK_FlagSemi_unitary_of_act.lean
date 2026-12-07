-- Prove2me | Theorems.hex_79.hex_be.Thm_GlobalTheory_ThK_FlagSemi_unitary_of_act
-- name    : GlobalTheory.ThK.FlagSemi.unitary_of_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:15.301474+00:00
-- url     : https://prove2.me/theorems/79beaa1a-f7c9-50dd-9152-b183a7018404
-- title:
--   Flag Semi: unitary of act
-- statement:
--   The Flag Semi construction uses the unitary of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L130-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChainEmbSuccMulVec.lean#L130-L150

import Mathlib
import Definitions.hex_ba.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbZero
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT
open GlobalTheory.LeviUnitary
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FlagSemi
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.FlagSemi.unitary_of_act {R : Type} [CommRing R] {n m : ℕ} {κ : Type} [Fintype κ] (c : R →+* R) {J : Matrix (Fin n) (Fin n) R}
    {J₁ : Matrix (Fin m) (Fin m) R} {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (hπ : π * ι = 1)
    (h1 : J * ι.map c = πᵀ * J₁) (h2 : ιᵀ * J = J₁ * π.map c) {g : Matrix (Fin n) (Fin n) R} (hg : gᵀ * J * g.map c = J)
    {X : Matrix (Fin n) κ R} (hX : π * X = 0) (hgX : g * X = X) {D : Matrix (Fin m) (Fin m) R} {B : Matrix κ (Fin m) R}
    (hD : ι * D = g * ι - X * B) : Dᵀ * J₁ * D.map c = J₁ := by sorry
