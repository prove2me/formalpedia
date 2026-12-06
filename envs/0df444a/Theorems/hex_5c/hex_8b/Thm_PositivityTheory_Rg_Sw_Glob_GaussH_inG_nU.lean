-- Prove2me | Theorems.hex_5c.hex_8b.Thm_PositivityTheory_Rg_Sw_Glob_GaussH_inG_nU
-- name    : PositivityTheory.Rg.Sw.Glob.GaussH.inG_nU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:59.398549+00:00
-- url     : https://prove2.me/theorems/5c8b3892-96c4-578a-aeb4-c81df8af0f13
-- title:
--   Gauss H: in G n U
-- statement:
--   The Gauss H construction uses the in G n U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussF.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussF.lean#L63-L66

import Definitions.hex_da.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussE
import Definitions.hex_b0.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GaussH.inG_nU {b : Matrix (Fin n) (Fin n) ℂ} (hb : bᴴ = b) : InG (nU b) := by sorry
