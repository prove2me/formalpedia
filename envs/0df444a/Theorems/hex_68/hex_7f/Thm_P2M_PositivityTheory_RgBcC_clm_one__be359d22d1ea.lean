-- Prove2me | Theorems.hex_68.hex_7f.Thm_P2M_PositivityTheory_RgBcC_clm_one__be359d22d1ea
-- name    : P2M_PositivityTheory_RgBcC_clm_one__be359d22d1ea
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:23.071078+00:00
-- url     : https://prove2.me/theorems/687f50be-769e-51c9-93c8-ed68481d2971
-- title:
--   P2 M Positivity Theory Rg Bc C clm one  be359d22d1ea: P2 M Positivity Theory Rg Bc C clm one  be359d22d1ea
-- statement:
--   The P2 M Positivity Theory Rg Bc C clm one  be359d22d1ea construction uses the P2 M Positivity Theory Rg Bc C clm one  be359d22d1ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L20-L20

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Definitions.hex_8c.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrameZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}

theorem P2M_PositivityTheory_RgBcC_clm_one__be359d22d1ea : clm lam (1 : Matrix (Ix n lam) (Ix n lam) ℂ) = 1 := by sorry

alias «PositivityTheory».«RgBcC».«clm_one'» := P2M_PositivityTheory_RgBcC_clm_one__be359d22d1ea
