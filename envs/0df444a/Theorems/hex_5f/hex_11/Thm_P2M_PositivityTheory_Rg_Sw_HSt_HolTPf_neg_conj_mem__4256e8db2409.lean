-- Prove2me | Theorems.hex_5f.hex_11.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_neg_conj_mem__4256e8db2409
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_neg_conj_mem__4256e8db2409
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:49:09.349904+00:00
-- url     : https://prove2.me/theorems/5f11ff77-42ab-5277-add6-ecfb26c29390
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf neg conj mem  4256e8db2409: P2 M Positivity Theory Rg Sw HSt Hol TPf neg conj mem  4256e8db2409
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf neg conj mem  4256e8db2409 construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf neg conj mem  4256e8db2409 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ContinuousQuad.lean#L168-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ContinuousQuad.lean#L168-L177

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_neg_conj_mem__4256e8db2409 {W : Fin n → Fin n → ℂ} (hW : W ∈ Dom n) :
    (-(Matrix.of W)ᴴ : Matrix (Fin n) (Fin n) ℂ) ∈ Dom n := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«neg_conj_mem'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_neg_conj_mem__4256e8db2409
