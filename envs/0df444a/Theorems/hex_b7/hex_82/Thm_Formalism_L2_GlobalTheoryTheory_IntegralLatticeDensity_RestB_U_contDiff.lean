-- Prove2me | Theorems.hex_b7.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_U_contDiff
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.U_contDiff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:50:40.127332+00:00
-- url     : https://prove2.me/theorems/b7829b9d-2bc3-50fa-abc9-b430d05f0fcd
-- title:
--   Rest B: U cont Diff
-- statement:
--   The Rest B construction uses the U cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/IsIntegralOfMemQbar.lean#L71-L77

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.U_contDiff (T : Tor D) (x : VC D N N') {G : VC D N N' → ℂ} (hG : ∀ m : ℕ, ContDiff ℂ m G) (m : ℕ) :
    ContDiff ℂ m (U D T x G) := by sorry
