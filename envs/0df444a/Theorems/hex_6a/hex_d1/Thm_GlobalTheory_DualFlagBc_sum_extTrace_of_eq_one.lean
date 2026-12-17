-- Prove2me | Theorems.hex_6a.hex_d1.Thm_GlobalTheory_DualFlagBc_sum_extTrace_of_eq_one
-- name    : GlobalTheory.DualFlagBc.sum_extTrace_of_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:30:53.929333+00:00
-- url     : https://prove2.me/theorems/6ad1e76d-8d00-58e9-aa14-0efd9032a083
-- title:
--   Dual Flag Bc: sum ext Trace of eq one
-- statement:
--   The Dual Flag Bc construction uses the sum ext Trace of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualFlagBottChernSum.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualFlagBottChernSum.lean#L44-L52

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_5f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnSeqShortExact
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCellFrameOfSpans
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_9b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChgFromBlocksEqOne
import Definitions.hex_67.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagBottChernSum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_aa.hex_c0.Thm_GlobalTheory_MixDens_NormalCoord_chg_submatrix_emb
import Theorems.hex_2f.hex_75.Thm_GlobalTheory_MixDens_NormalCoord_emb_injective
import Theorems.hex_90.hex_39.Thm_GlobalTheory_MixDens_NormalCoord_exists_upper_chg_eq_one
import Theorems.hex_db.hex_70.Thm_GlobalTheory_MixDens_NormalCoord_sum_Iio
import Theorems.hex_06.hex_6e.Thm_GlobalTheory_Specialise_LocAt_emb_injective
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f5.hex_11.Thm_PIW_ENSpec_emb_injective
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.FlagCell
open GlobalTheory.MixDens (emb)
open GlobalTheory.MixDens.NormalCoord (emb_injective chg_submatrix_emb exists_upper_chg_eq_one sum_Iio)
open GlobalTheory.Twist (resM resM_resM resM_self app_resM)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.DualFlagBc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {N : ℕ} {K : E → Matrix (Fin N) (Fin N) ℂ} {z : E}

theorem GlobalTheory.DualFlagBc.sum_extTrace_of_eq_one (h : MContDiffAt 1 K z) (hp : ∀ᶠ x in 𝓝 z, (K x).PosDef) (h1 : K z = 1) (ξ η : E) :
    ∑ i, extTrace (fun x => (K x).submatrix (emb i) (emb i)) z ξ η =
      kappa * ∑ i, ∑ a, if a < i then mdel K z ξ a i * star (mdel K z η a i) else 0 := by sorry
