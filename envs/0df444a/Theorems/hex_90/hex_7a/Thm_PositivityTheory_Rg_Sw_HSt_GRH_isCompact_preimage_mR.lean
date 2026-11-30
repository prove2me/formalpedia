-- Prove2me | Theorems.hex_90.hex_7a.Thm_PositivityTheory_Rg_Sw_HSt_GRH_isCompact_preimage_mR
-- name    : PositivityTheory.Rg.Sw.HSt.GRH.isCompact_preimage_mR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:58:28.145479+00:00
-- url     : https://prove2.me/theorems/907a4e97-f10b-5a29-bf85-68ebe0219e4d
-- title:
--   GRH: is Compact preimage m R
-- statement:
--   The GRH construction uses the is Compact preimage m R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/GRHaar.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/GRHaar.lean#L54-L55

import Mathlib
import Definitions.hex_63.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DerivativeVacuumDilationsAlt
import Definitions.hex_58.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_GRHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.GRH
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.GRH.isCompact_preimage_mR {C : Set (M2 n)} (hC : IsCompact C) : IsCompact ((mR : GR n → M2 n) ⁻¹' C) := by sorry
