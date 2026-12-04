-- Prove2me | Theorems.hex_7f.hex_4f.Thm_P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nU__9bdb97fe853e
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nU__9bdb97fe853e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:55.281352+00:00
-- url     : https://prove2.me/theorems/7f4f3d5b-e8e4-540d-a086-58a1e73179a5
-- title:
--   P2 M Positivity Theory Rg Sw HSt Hol TPf z Of n U  9bdb97fe853e: P2 M Positivity Theory Rg Sw HSt Hol TPf z Of n U  9bdb97fe853e
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Hol TPf z Of n U  9bdb97fe853e construction uses the P2 M Positivity Theory Rg Sw HSt Hol TPf z Of n U  9bdb97fe853e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SphericalSectionUnipotentInvariant.lean#L37-L51

import Mathlib
import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_b4.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_NormDetFirstBlockCompact
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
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
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nU__9bdb97fe853e (h : Matrix (Fin n) (Fin n) ℂ) (x y : GR n) (hx : mR x = nU h) : zOf (x * y) = zOf y + h := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«HolTPf».«zOf_nU'» := P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nU__9bdb97fe853e
