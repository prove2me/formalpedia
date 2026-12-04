-- Prove2me | Theorems.hex_b9.hex_ee.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj__bfbe0cabf23a
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj__bfbe0cabf23a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:10:48.901757+00:00
-- url     : https://prove2.me/theorems/b9eee8b9-2324-5d90-a541-d6ed9921e898
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj  bfbe0cabf23a: P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj  bfbe0cabf23a
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj  bfbe0cabf23a construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf z Of surj  bfbe0cabf23a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L74-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L74-L87

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj__bfbe0cabf23a {W : Fin n → Fin n → ℂ} (hW : W ∈ Dom n) : ∃ y : GR n, zOf y = W := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«zOf_surj'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj__bfbe0cabf23a
