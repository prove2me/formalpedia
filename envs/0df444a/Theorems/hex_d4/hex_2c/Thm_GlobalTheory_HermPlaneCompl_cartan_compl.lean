-- Prove2me | Theorems.hex_d4.hex_2c.Thm_GlobalTheory_HermPlaneCompl_cartan_compl
-- name    : GlobalTheory.HermPlaneCompl.cartan_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:42.802802+00:00
-- url     : https://prove2.me/theorems/d42c67f4-eaee-50cb-a773-d9650b8d5af7
-- title:
--   Herm Plane Compl: cartan compl
-- statement:
--   The Herm Plane Compl construction uses the cartan compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSplitBasisCompl.lean#L149-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSplitBasisCompl.lean#L149-L162

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_04.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeComapMulVecLinOfLeftInverseMatrix
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementDualLattice
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementSplitBasis
import Definitions.hex_12.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneCartanInvolution
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
open GlobalTheory GlobalTheory.HermPlaneCompl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}

theorem GlobalTheory.HermPlaneCompl.cartan_compl (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ i₀ i₁)
    (P : Matrix (Fin n₁) (Fin n) E) (hP : P * H.ι = 1) (w : InfinitePlace F) :
    IsCartan (X₁.J.map (B.emb w).1) (X₁.θ w) := by sorry
