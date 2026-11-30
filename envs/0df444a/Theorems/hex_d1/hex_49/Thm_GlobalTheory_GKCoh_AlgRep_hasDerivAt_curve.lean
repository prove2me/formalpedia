-- Prove2me | Theorems.hex_d1.hex_49.Thm_GlobalTheory_GKCoh_AlgRep_hasDerivAt_curve
-- name    : GlobalTheory.GKCoh.AlgRep.hasDerivAt_curve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:47:37.761438+00:00
-- url     : https://prove2.me/theorems/d149beab-ab6d-59af-adb9-53d8be20cf25
-- title:
--   Alg Rep: has Deriv At curve
-- statement:
--   The Alg Rep construction uses the has Deriv At curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsTemperedGLOfIsUnitaryLSeg.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/IsTemperedGLOfIsUnitaryLSeg.lean#L83-L90

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve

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
open GlobalTheory.GKCoh.AlgRep

theorem GlobalTheory.GKCoh.AlgRep.hasDerivAt_curve (Ξ : AlgRep E a) (c : ℝ → GL (Fin a) (Cinf E)) (X : Lie E a) (h0 : c 0 = 1)
    (hc : HasDerivAt (fun t => toL (c t).val) X 0) (i j : Fin Ξ.d) :
    HasDerivAt (fun t => Ξ.mat (c t) i j) (Ξ.dmat X i j) 0 := by sorry
