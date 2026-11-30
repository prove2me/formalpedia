-- Prove2me | Theorems.hex_d5.hex_0d.Thm_P2M_GlobalTheory_OddFrame_ThirdDiv_re___zpow_d2bb30d789be
-- name    : P2M_GlobalTheory_OddFrame_ThirdDiv_re___zpow_d2bb30d789be
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:29:14.577403+00:00
-- url     : https://prove2.me/theorems/d50d8ad5-d860-4b30-a32f-b4ca79ad2537
-- title:
--   P2 M Global Theory Odd Frame Third Div re   zpow d2bb30d789be: P2 M Global Theory Odd Frame Third Div re   zpow d2bb30d789be
-- statement:
--   The P2 M Global Theory Odd Frame Third Div re   zpow d2bb30d789be construction uses the P2 M Global Theory Odd Frame Third Div re   zpow d2bb30d789be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThree.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThree.lean#L34-L48

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame GlobalTheory.OddFrame.ThirdDiv

theorem P2M_GlobalTheory_OddFrame_ThirdDiv_re___zpow_d2bb30d789be {w : ℤ} (hw : Odd w) :
    (μ ^ (-w)).re = if (3 : ℤ) ∣ w then -1 else 1 / 2 := by sorry

alias «GlobalTheory».«OddFrame».«ThirdDiv».«re_μ_zpow» := P2M_GlobalTheory_OddFrame_ThirdDiv_re___zpow_d2bb30d789be
