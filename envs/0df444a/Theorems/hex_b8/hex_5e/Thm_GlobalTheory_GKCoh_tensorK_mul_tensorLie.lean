-- Prove2me | Theorems.hex_b8.hex_5e.Thm_GlobalTheory_GKCoh_tensorK_mul_tensorLie
-- name    : GlobalTheory.GKCoh.tensorK_mul_tensorLie
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:22.840767+00:00
-- url     : https://prove2.me/theorems/b85e633d-6e9c-5f55-b1a3-3c533f0b8e9a
-- title:
--   GKCoh: tensor K mul tensor Lie
-- statement:
--   The GKCoh construction uses the tensor K mul tensor Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsTemperedGLOfIsUnitaryLSeg.lean#L283-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsTemperedGLOfIsUnitaryLSeg.lean#L283-L291

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.GKCoh
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.GKCoh.tensorK_mul_tensorLie (π : CuspSub E a) (Ξ : AlgRep E a) (k : Kinf E a) (X : Herm E a) :
    tensorK π Ξ k * tensorLie π Ξ (toL X.1) = tensorLie π Ξ (toL (adHerm k X).1) * tensorK π Ξ k := by sorry
