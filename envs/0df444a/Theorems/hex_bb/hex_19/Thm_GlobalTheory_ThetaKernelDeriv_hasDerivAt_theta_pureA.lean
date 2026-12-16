-- Prove2me | Theorems.hex_bb.hex_19.Thm_GlobalTheory_ThetaKernelDeriv_hasDerivAt_theta_pureA
-- name    : GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_pureA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:21:08.220553+00:00
-- url     : https://prove2.me/theorems/bb19545c-192c-59ab-8a56-d473533b895d
-- title:
--   Theta Kernel Deriv: has Deriv At theta pure A
-- statement:
--   The Theta Kernel Deriv construction uses the has Deriv At theta pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairThetaUniformBoundFamily.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairThetaUniformBoundFamily.lean#L39-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamily
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.ThetaKernelDeriv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {M : Model σ Y W} {χY χW : Chr F E} {om : Rep σ Y W}
  {r s r' s' : ℕ}

theorem GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_pureA (hB : ThetaBasic) (hP : IsPair B M χY χW om r s r' s')
    {φ : (Fin n × Fin d → Af F) → ℂ} (hφ : φ ∈ SB (Fin n × Fin d → Af F)) (f : ℝ → SInf F (Fin n × Fin d))
    (f₁ : SInf F (Fin n × Fin d)) (hf : Tendsto (fun t : ℝ => t⁻¹ • (f t - f 0)) (𝓝[≠] 0) (𝓝 f₁)) (g : UA σ Y.J)
    (h : UA σ W.J) :
    HasDerivAt (fun t : ℝ => theta om (pureA F (f t) φ) g h) (theta om (pureA F f₁ φ) g h) 0 := by sorry
