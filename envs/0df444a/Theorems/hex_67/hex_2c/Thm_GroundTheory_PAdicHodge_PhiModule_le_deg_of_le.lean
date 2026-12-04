-- Prove2me | Theorems.hex_67.hex_2c.Thm_GroundTheory_PAdicHodge_PhiModule_le_deg_of_le
-- name    : GroundTheory.PAdicHodge.PhiModule.le_deg_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:46:23.606354+00:00
-- url     : https://prove2.me/theorems/672ced97-4eaf-5069-9caa-45e7d3508677
-- title:
--   Phi Module: le deg of le
-- statement:
--   The Phi Module construction uses the le deg of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L286-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L286-L334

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

theorem GroundTheory.PAdicHodge.PhiModule.le_deg_of_le (hψ : Robba.IsGaussScaling ψ Q) (hQ : 0 < Q)
    (hψn : ∀ u : (Robba K)ˣ, Robba.norm1 (ψ u) = Robba.norm1 (u : Robba K))
    {Φ : M →ₛₗ[ψ] M} {I N : Submodule (Robba K) M} (hIN : I ≤ N) (hI : IsStable Φ I)
    (hN : IsStable Φ N) [Module.Free (Robba K) I] [Module.Finite (Robba K) I]
    [Module.Free (Robba K) N] [Module.Finite (Robba K) N] (hIphi : IsPhiModule (restrict Φ I hI))
    (hNphi : IsPhiModule (restrict Φ N hN)) (hrank : finrank (Robba K) I = finrank (Robba K) N) :
    deg (Robba.unitOrd ψ hψn) (restrict Φ N hN) ≤ deg (Robba.unitOrd ψ hψn) (restrict Φ I hI) := by sorry
