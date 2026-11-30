-- Prove2me | Theorems.hex_78.hex_46.Thm_PositivityTheory_Rg_Ming_NfX_nf1
-- name    : PositivityTheory.Rg.Ming.NfX.nf1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:59:46.385796+00:00
-- url     : https://prove2.me/theorems/784613ae-8d85-5dfb-a526-b3c94467aa39
-- title:
--   Nf X: nf1
-- statement:
--   The Nf X construction uses the nf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L137-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ExtBasis.lean#L137-L210

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
set_option maxHeartbeats 1000000

theorem PositivityTheory.Rg.Ming.NfX.nf1 {k : Type*} [Field k] {n r j : ℕ} (x : Matrix (Fin n) (Fin r) k) (hx : x.rank = j) :
    ∃ (H : GL (Fin n) k) (G : GL (Fin r) k), x = H.val * E k n r j * G.val := by sorry
