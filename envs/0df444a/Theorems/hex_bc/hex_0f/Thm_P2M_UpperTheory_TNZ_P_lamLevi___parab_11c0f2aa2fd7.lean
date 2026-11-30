-- Prove2me | Theorems.hex_bc.hex_0f.Thm_P2M_UpperTheory_TNZ_P_lamLevi___parab_11c0f2aa2fd7
-- name    : P2M_UpperTheory_TNZ_P_lamLevi___parab_11c0f2aa2fd7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:27.209082+00:00
-- url     : https://prove2.me/theorems/bc0f83a0-abb7-5bc7-b631-af22a00f318b
-- title:
--   P2 M Upper Theory TNZ P lam Levi   parab 11c0f2aa2fd7: P2 M Upper Theory TNZ P lam Levi   parab 11c0f2aa2fd7
-- statement:
--   The P2 M Upper Theory TNZ P lam Levi   parab 11c0f2aa2fd7 construction uses the P2 M Upper Theory TNZ P lam Levi   parab 11c0f2aa2fd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamLevi.lean#L44-L66

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_dd.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_lamLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem P2M_UpperTheory_TNZ_P_lamLevi___parab_11c0f2aa2fd7 (p : parab k G.e) (a : Fin G.s) :
    G.Δ a (p : GL (Fin n) k) =
      ((∏ b : Fin G.s, (if b ≤ a then GeneralLinearGroup.det (leviProj k G.e p b) else 1) : kˣ) : k) := by sorry

alias «UpperTheory».«TNZ».«P_lamLevi».«Δ_parab» := P2M_UpperTheory_TNZ_P_lamLevi___parab_11c0f2aa2fd7
