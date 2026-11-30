-- Prove2me | Theorems.hex_7e.hex_62.Thm_PositivityTheory_RgUd_T_AdjPf_dc
-- name    : PositivityTheory.RgUd.T.AdjPf.dc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:39:36.523134+00:00
-- url     : https://prove2.me/theorems/7e62cfd7-da21-5b52-bf5b-9c8c47b4c6b1
-- title:
--   Adj Pf: dc
-- statement:
--   The Adj Pf construction uses the dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/AdjointSemisimple/AdjunctionCharZero.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/AdjointSemisimple/AdjunctionCharZero.lean#L7-L46

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_08.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_AdjointSemisimple_AdjunctionCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.AdjPf
open Module PositivityTheory.RgUd.T

theorem PositivityTheory.RgUd.T.AdjPf.dc {k : Type} [Field k] {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
    (hc : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hr : IsReduced Z) (x : Matrix (Fin n) (Fin n) k)
    (hx : ∀ y ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)), x * y = y * x) : x ∈ Z := by sorry
