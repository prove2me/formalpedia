-- Prove2me | Theorems.hex_8a.hex_bb.Thm_GlobalTheory_Ex_Arch_Dict_tx_isPt_pow
-- name    : GlobalTheory.Ex.Arch.Dict.tx_isPt_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:52.681481+00:00
-- url     : https://prove2.me/theorems/8abb3331-29a0-5bc4-bb80-196943df1154
-- title:
--   Dict: tx is Pt pow
-- statement:
--   The Dict construction uses the tx is Pt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean#L69-L77

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}
open GlobalTheory.Ex.Arch.Dict
variable (d : Dict N B)

theorem GlobalTheory.Ex.Arch.Dict.tx_isPt_pow (h : PtSt) {v : B.V} {g : N.Gt} (hg : d.IsPt v g) (n : ℕ) : d.IsPt ((n : ℂ) • v) (g ^ n) := by sorry
