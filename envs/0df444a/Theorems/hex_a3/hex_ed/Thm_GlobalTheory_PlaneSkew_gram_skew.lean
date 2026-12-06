-- Prove2me | Theorems.hex_a3.hex_ed.Thm_GlobalTheory_PlaneSkew_gram_skew
-- name    : GlobalTheory.PlaneSkew.gram_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:50.322323+00:00
-- url     : https://prove2.me/theorems/a3ed68af-68ed-5f5c-b5bf-97f402e3dd3a
-- title:
--   Plane Skew: gram skew
-- statement:
--   The Plane Skew construction uses the gram skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianSelfDualLatticeHyperbolicPlaneSplit.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianSelfDualLatticeHyperbolicPlaneSplit.lean#L56-L63

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_b6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSkewHermitianCmStatement
import Definitions.hex_79.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewHermitianLatticeSplitsHyperbolicPlanStatement
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePrimitiveInLatticeAtSplitPrimesStatement
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionalIdealSmulMemLatticeStatement
import Definitions.hex_cb.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbeddingStatement
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalComplementHyperbolicPlaneLatticeSelfDuStatement
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceLocalLatticeBasisHyperbolicPlaneStatement
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureHyperbolicPlaneOrthComplemeStatement
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHermitianSignatureStatement
import Definitions.hex_b0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtensionStatement
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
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
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (splitPrime IsSplitBasis)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n₁ : ℕ}

theorem GlobalTheory.PlaneSkew.gram_skew (h : IsCMExt F E σ) {J : Matrix (Fin n) (Fin n) E} (hJ : ∀ i j, σ (J j i) = -J i j)
    (ι : Matrix (Fin n) (Fin n₁) E) (i j : Fin n₁) :
    σ ((ιᵀ * J * ι.map σ) j i) = -(ιᵀ * J * ι.map σ) i j := by sorry
