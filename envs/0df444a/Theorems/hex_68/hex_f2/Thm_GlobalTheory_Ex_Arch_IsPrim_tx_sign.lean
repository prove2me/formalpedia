-- Prove2me | Theorems.hex_68.hex_f2.Thm_GlobalTheory_Ex_Arch_IsPrim_tx_sign
-- name    : GlobalTheory.Ex.Arch.IsPrim.tx_sign
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:26.913134+00:00
-- url     : https://prove2.me/theorems/68f2d553-15b7-5b5d-bc9f-575e52c08897
-- title:
--   Is Prim: tx sign
-- statement:
--   The Is Prim construction uses the tx sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean#L129-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TxStOfPtSt.lean#L129-L148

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

theorem GlobalTheory.Ex.Arch.IsPrim.tx_sign {w₀ : O} (h : IsPrim B w₀) (la : B.La) :
    (B.psi la.y : ℂ) =
      (-1) ^ B.EF la (w₀ • la) * Complex.exp (-(lin B la (B.P0 la) / 2)) * B.ah la.l (B.ct la.y) := by sorry
