-- Prove2me | Theorems.hex_72.hex_65.Thm_PositivityTheory_RgBcC_VC_GFA_mulVec_eq_sum
-- name    : PositivityTheory.RgBcC.VC.GFA.mulVec_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:24:55.355651+00:00
-- url     : https://prove2.me/theorems/7265806a-0f0f-5482-b74d-3cd7fbade886
-- title:
--   GFA: mul Vec eq sum
-- statement:
--   The GFA construction uses the mul Vec eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/GelFlagA.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/GelFlagA.lean#L14-L16

import Definitions.hex_19.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_UnitaryMemGLs
import Definitions.hex_4e.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlagA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.GFA
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.VC.GFA.mulVec_eq_sum (g : Mat n) (c : Fin n → ℂ) : g *ᵥ c = ∑ j, c j • (fun i => g i j) := by sorry
