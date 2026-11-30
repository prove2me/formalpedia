-- Prove2me | Theorems.hex_80.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cii
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cii
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:25:28.053509+00:00
-- url     : https://prove2.me/theorems/80fd3dba-186b-5b84-bf6c-6e77bcda2e52
-- title:
--   Pf: Cii
-- statement:
--   The Pf construction uses the Cii property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L538-L548
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L538-L548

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cii (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j < X.mm) :
    (∀ l ≤ X.G.P.r, X.vGeK (X.cl v m (j + 1) l) 0) ∧
      X.vGeK (X.cl v m (j + 1) X.G.P.r) (X.alEven v) := by sorry
