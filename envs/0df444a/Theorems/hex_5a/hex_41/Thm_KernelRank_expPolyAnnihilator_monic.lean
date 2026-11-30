-- Prove2me | Theorems.hex_5a.hex_41.Thm_KernelRank_expPolyAnnihilator_monic
-- name    : KernelRank.expPolyAnnihilator_monic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T02:11:03.124993+00:00
-- url     : https://prove2.me/theorems/5a414235-c82e-4c4a-ac63-3cdd085e82e6
-- title:
--   Kernel Rank: exp Poly Annihilator monic
-- statement:
--   The Kernel Rank construction uses the exp Poly Annihilator monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/OlliNiemitalo/kernel-rank-lean/blob/a406bf6714fea09066eb0ef896d01df205145675/KernelRankLean/ComplexRank.lean#L150-L152
-- source:
--   https://github.com/OlliNiemitalo/kernel-rank-lean/blob/a406bf6714fea09066eb0ef896d01df205145675/KernelRankLean/ComplexRank.lean#L150-L152

import Definitions.hex_d7.hex_6d.Def_KernelRankLean_Differential
import Definitions.hex_7a.hex_b7.Def_KernelRankLean_RealExpPoly
import Definitions.hex_34.hex_97.Def_KernelRankLean_ComplexRank
set_option autoImplicit true
open Complex Polynomial NNReal
open KernelRank

theorem KernelRank.expPolyAnnihilator_monic {ι : Type*} [Fintype ι] (P : ι → ℂ[X]) (rate : ι → ℂ) :
    (expPolyAnnihilator P rate).Monic := by sorry
