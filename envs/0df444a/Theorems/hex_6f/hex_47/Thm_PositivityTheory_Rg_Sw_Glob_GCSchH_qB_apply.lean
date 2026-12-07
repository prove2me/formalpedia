-- Prove2me | Theorems.hex_6f.hex_47.Thm_PositivityTheory_Rg_Sw_Glob_GCSchH_qB_apply
-- name    : PositivityTheory.Rg.Sw.Glob.GCSchH.qB_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:00.685899+00:00
-- url     : https://prove2.me/theorems/6f47be3d-f47a-5b6f-9678-51543c2a7739
-- title:
--   GCSch H: q B apply
-- statement:
--   The GCSch H construction uses the q B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GCSchB.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GCSchB.lean#L34-L35

import Definitions.hex_42.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GCSchA
import Definitions.hex_54.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GCSchB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GCSchH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GCSchH.qB_apply (S S' : Finset (Fin m)) (c : ℝ) (Z Z' : Matrix (Fin n) (Fin n) ℂ) (u v : Fin m → Fin n → ℂ) :
    qB S S' c Z Z' u v = qF S S' c Z Z' u v := by sorry
