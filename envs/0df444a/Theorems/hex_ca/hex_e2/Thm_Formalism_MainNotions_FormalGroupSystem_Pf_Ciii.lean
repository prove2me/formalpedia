-- Prove2me | Theorems.hex_ca.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Ciii
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Ciii
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:20:45.690748+00:00
-- url     : https://prove2.me/theorems/cae289b3-e429-5f0f-9a2c-67f0433c0cee
-- title:
--   Pf: Ciii
-- statement:
--   The Pf construction uses the Ciii property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L608-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L608-L616

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Ciii (D : Formalism.BasicNotions.D7) (h3 : PointsLemma D X) (h2b : MassRatio₂ D X) (v : X.Pl) (u m : ℕ → X.G.Kf)
    (hu : ∀ l ∈ Icc 1 X.mm, X.vEqK (u l) 0) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j < X.mm) : ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Zop v u m (j + 1) (X.Kz j G))
      (X.gv v (j + 1) + ∑ v' ∈ univ.erase v, X.g0v v' (j + 1) - X.dG j) := by sorry
