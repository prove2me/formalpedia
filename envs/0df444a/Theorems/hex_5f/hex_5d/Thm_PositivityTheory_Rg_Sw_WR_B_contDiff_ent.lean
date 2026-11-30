-- Prove2me | Theorems.hex_5f.hex_5d.Thm_PositivityTheory_Rg_Sw_WR_B_contDiff_ent
-- name    : PositivityTheory.Rg.Sw.WR.B.contDiff_ent
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:50:14.013809+00:00
-- url     : https://prove2.me/theorems/5f5daed4-d224-4844-a85d-ff0b497af469
-- title:
--   B: cont Diff ent
-- statement:
--   The B construction uses the cont Diff ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MollifiedIntegrability/ClsBound.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MollifiedIntegrability/ClsBound.lean#L180-L185

import Definitions.hex_9a.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundB
import Definitions.hex_01.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.WR.B.contDiff_ent {s : ℂ} (hs : s = 1 ∨ s = -1) (e : Bool × Fin n × Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (ent (n := n) s e) := by sorry
