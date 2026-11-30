-- Prove2me | Theorems.hex_ce.hex_f0.Thm_GlobalTheory_GKCoh_dCo_cons
-- name    : GlobalTheory.GKCoh.dCo_cons
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:46:31.137099+00:00
-- url     : https://prove2.me/theorems/cef09842-a6cf-5194-bc83-2c2ad9f487f7
-- title:
--   GKCoh: d Co cons
-- statement:
--   The GKCoh construction uses the d Co cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsTemperedGLOfIsUnitaryLSeg.lean#L224-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsTemperedGLOfIsUnitaryLSeg.lean#L224-L233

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
omit [NumberField E]
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
  (κ : Kinf E a → Module.End ℂ M) (L : Lie E a →ₗ[ℝ] Module.End ℂ M)
variable {κ L}

theorem GlobalTheory.GKCoh.dCo_cons {q : ℕ} (ω : Herm E a [⋀^Fin (q + 1)]→ₗ[ℝ] M) (Z : Herm E a) (X : Fin (q + 1) → Herm E a) :
    dCo L ω (Matrix.vecCons Z X) = L (toL Z.1) (ω X) - dCo L (ω.curryLeft Z) X := by sorry
