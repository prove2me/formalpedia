-- Prove2me | Theorems.hex_7f.hex_36.Thm_GroundTheory_PAdicHodge_PhiModule_deg_twistIter
-- name    : GroundTheory.PAdicHodge.PhiModule.deg_twistIter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:49.985652+00:00
-- url     : https://prove2.me/theorems/7f36924a-f529-5a27-b518-f0e999b1453c
-- title:
--   Phi Module: deg twist Iter
-- statement:
--   The Phi Module construction uses the deg twist Iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L123-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L123-L130

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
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

theorem GroundTheory.PAdicHodge.PhiModule.deg_twistIter {Φ : M →ₛₗ[F.phi] M} (hΦ : IsPhiModule Φ) (s : ℚ) :
    deg (F.unitOrdPow s.den) (twistIter F Φ s) =
      s.den * deg F.unitOrd Φ - finrank (Robba K) M * s.num := by sorry
