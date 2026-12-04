-- Prove2me | Theorems.hex_ba.hex_03.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isUnit_det
-- name    : GroundTheory.PAdicHodge.PhiModule.IsEtale.isUnit_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:11.126893+00:00
-- url     : https://prove2.me/theorems/ba03a65f-5d08-59de-83be-c6375f447461
-- title:
--   Is Etale: is Unit det
-- statement:
--   The Is Etale construction uses the is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L340-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L340-L347

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]

theorem GroundTheory.PAdicHodge.PhiModule.IsEtale.isUnit_det {Ψ : M →ₛₗ[ψ] M} {b : Basis (Fin (finrank (Robba K) M)) (Robba K) M}
    (hb : (∀ i j, phiMatrix b Ψ i j ∈ Robba.intBounded K) ∧ Robba.norm1 (phiMatrix b Ψ).det = 1) :
    IsUnit (phiMatrix b Ψ).det := by sorry
