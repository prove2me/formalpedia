-- Prove2me | Theorems.hex_ab.hex_9a.Thm_P2M_GlobalTheory_ArchUniq_Coord_gram__y_c8c304c67fec
-- name    : P2M_GlobalTheory_ArchUniq_Coord_gram__y_c8c304c67fec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:57.664875+00:00
-- url     : https://prove2.me/theorems/ab9add55-55ed-58c1-be13-84bacd8290a6
-- title:
--   P2 M Global Theory Arch Uniq Coord gram  y c8c304c67fec: P2 M Global Theory Arch Uniq Coord gram  y c8c304c67fec
-- statement:
--   The P2 M Global Theory Arch Uniq Coord gram  y c8c304c67fec construction uses the P2 M Global Theory Arch Uniq Coord gram  y c8c304c67fec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulRealAdEqZero.lean#L313-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulRealAdEqZero.lean#L313-L319

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}

theorem P2M_GlobalTheory_ArchUniq_Coord_gram__y_c8c304c67fec (hA : H'.IsAdapted σ B W W₁ i₀ i₁) :
    H'.ιᵀ * W.J * (Matrix.replicateCol Unit H'.y).map σ = 0 := by sorry

alias «GlobalTheory».«ArchUniq».«Coord».«gram_ιy» := P2M_GlobalTheory_ArchUniq_Coord_gram__y_c8c304c67fec
