-- Prove2me | Theorems.hex_b0.hex_79.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_root
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:36:53.832112+00:00
-- url     : https://prove2.me/theorems/b079031e-ae8b-4acb-9f95-c1c6dcc24f73
-- title:
--   Pf: sx root
-- statement:
--   The Pf construction uses the sx root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean#L61-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean#L61-L93

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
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
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_root (ζ : K0 p) (hζ : ζ ^ (p ^ 2 - 1) = 1) :
    ∃ w : WW p, wK p w = ζ ∧ (sigW p)^[2] w = w ∧ wK p (sigW p w) = ζ ^ p := by sorry
