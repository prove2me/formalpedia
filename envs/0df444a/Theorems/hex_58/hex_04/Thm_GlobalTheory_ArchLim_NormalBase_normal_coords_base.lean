-- Prove2me | Theorems.hex_58.hex_04.Thm_GlobalTheory_ArchLim_NormalBase_normal_coords_base
-- name    : GlobalTheory.ArchLim.NormalBase.normal_coords_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:54:01.073481+00:00
-- url     : https://prove2.me/theorems/580488d2-30a5-5a39-9123-f3787ecb2f7b
-- title:
--   Normal Base: normal coords base
-- statement:
--   The Normal Base construction uses the normal coords base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityOfTriangular.lean#L101-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityOfTriangular.lean#L101-L321

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_d0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityOfTriangular
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_aa.hex_c0.Thm_GlobalTheory_MixDens_NormalCoord_chg_submatrix_emb
import Theorems.hex_62.hex_0c.Thm_GlobalTheory_MixDens_NormalCoord_conn_zero_vec
import Theorems.hex_94.hex_39.Thm_GlobalTheory_MixDens_NormalCoord_ddbar_rootWt
import Theorems.hex_06.hex_70.Thm_GlobalTheory_MixDens_NormalCoord_det_low
import Theorems.hex_2f.hex_75.Thm_GlobalTheory_MixDens_NormalCoord_emb_injective
import Theorems.hex_40.hex_8a.Thm_GlobalTheory_MixDens_NormalCoord_norm_diag_prod_eq_jacDens
import Theorems.hex_b8.hex_7e.Thm_GlobalTheory_MixDens_NormalCoord_sum_low_signed
import Theorems.hex_06.hex_6e.Thm_GlobalTheory_Specialise_LocAt_emb_injective
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_f5.hex_11.Thm_PIW_ENSpec_emb_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.NormalBase
open GlobalTheory.MixDens.NormalCoordBase
open GlobalTheory.MixDens.NormalCoord (emb_injective chg_submatrix_emb sum_low_signed norm_diag_prod_eq_jacDens det_low
  ddbar_rootWt conn_zero_vec)
set_option maxHeartbeats 1000000

theorem GlobalTheory.ArchLim.NormalBase.normal_coords_base : ∀ (n r D : ℕ) (ε : Fin D ≃ Fin n ⊕ Low r) (G : V n → Matrix (Fin r) (Fin r) ℂ) (ψ : V n → ℝ) (u : V n), MContDiffAt ∞ G u → (∀ᶠ v in 𝓝 u, (G v).PosDef) → ContDiffAt ℝ 2 ψ u → ∀ (x : Low r → ℂ) (T : Matrix (Fin r) (Fin r) ℂ), (∀ a c : Fin r, c < a → T a c = 0) → chg T (chg (uni x) (G u)) = 1 → ∃ J : Matrix (Fin D) (Fin D) ℂ, ‖J.det‖ ^ 2 = jacDens (G u) x ∧ (∀ i : Fin r, cHess D (fun v => (rootWt ε G i v : ℂ)) (pt ε u x) = chg J ((fromBlocks (Matrix.of fun j l : Fin n => ((uni x * T)⁻¹ * curv G u (bas n j) (bas n l) * (uni x * T)) i i) 0 0 (diagonal fun s : Low r => ((if i = s.1.1 then 1 else 0) - if i = s.1.2 then 1 else 0 : ℂ))).submatrix ε ε)) ∧ cHess D (fun v => (ψ (base ε v) : ℂ)) (pt ε u x) = chg J ((fromBlocks (cHess n (fun v => (ψ v : ℂ)) u) 0 0 (0 : Matrix (Low r) (Low r) ℂ)).submatrix ε ε) := by sorry
