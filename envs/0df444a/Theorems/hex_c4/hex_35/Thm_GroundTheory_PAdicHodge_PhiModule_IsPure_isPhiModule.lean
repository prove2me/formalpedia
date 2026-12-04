-- Prove2me | Theorems.hex_c4.hex_35.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_isPhiModule
-- name    : GroundTheory.PAdicHodge.PhiModule.IsPure.isPhiModule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:24.927933+00:00
-- url     : https://prove2.me/theorems/c43510b7-6554-533b-9b7e-6519bf8541f9
-- title:
--   Is Pure: is Phi Module
-- statement:
--   The Is Pure construction uses the is Phi Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L120-L121

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_6e.hex_91.Thm_GroundTheory_PAdicHodge_PhiModule_IsEtale_isPhiModule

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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}

theorem GroundTheory.PAdicHodge.PhiModule.IsPure.isPhiModule {Φ : M →ₛₗ[F.phi] M} {s : ℚ} (h : IsPure F Φ s) : IsPhiModule Φ := by sorry
