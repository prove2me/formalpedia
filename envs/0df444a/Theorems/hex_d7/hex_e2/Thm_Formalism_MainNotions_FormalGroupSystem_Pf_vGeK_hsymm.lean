-- Prove2me | Theorems.hex_d7.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_hsymm
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_hsymm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:20.005255+00:00
-- url     : https://prove2.me/theorems/d7e2a69d-d581-4d10-8b7e-015f6e5de6c0
-- title:
--   Pf: v Ge K hsymm
-- statement:
--   The Pf construction uses the v Ge K hsymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L508-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L508-L522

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_hsymm (v : X.Pl) (m : ℕ → X.G.Kf) (hm : ∀ l ∈ Icc 1 X.mm, X.vEqK (m l) (X.vm v l)) (j : ℕ)
    (hj : j ≤ X.mm) (l : ℕ) :
    X.vGeK (MvPolynomial.eval (X.FF v m j) (MvPolynomial.hsymm (Fin j × Fin (X.t + 1)) X.G.Kf l))
      ((l : ℝ) * ((muZ X.t (X.w v) j : ℤ) : ℝ)) := by sorry
