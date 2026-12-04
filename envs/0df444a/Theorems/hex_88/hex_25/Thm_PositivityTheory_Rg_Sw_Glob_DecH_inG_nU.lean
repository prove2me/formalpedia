-- Prove2me | Theorems.hex_88.hex_25.Thm_PositivityTheory_Rg_Sw_Glob_DecH_inG_nU
-- name    : PositivityTheory.Rg.Sw.Glob.DecH.inG_nU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:55:53.620895+00:00
-- url     : https://prove2.me/theorems/88257982-7f19-5ffb-b6d2-afb057acdd2b
-- title:
--   Dec H: in G n U
-- statement:
--   The Dec H construction uses the in G n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L16-L19

import Definitions.hex_06.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompB
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DecH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DecH.inG_nU {b : Matrix (Fin n) (Fin n) ℂ} (hb : bᴴ = b) : InG (nU b) := by sorry
