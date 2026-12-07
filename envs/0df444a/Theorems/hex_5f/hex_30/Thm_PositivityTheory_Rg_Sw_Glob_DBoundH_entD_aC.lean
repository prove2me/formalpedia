-- Prove2me | Theorems.hex_5f.hex_30.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_aC
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundH.entD_aC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:50.898292+00:00
-- url     : https://prove2.me/theorems/5f306860-0576-5bff-a888-6a0aa3c6b6b0
-- title:
--   DBound H: ent D a C
-- statement:
--   The DBound H construction uses the ent D a C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L57-L69

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.Rg.Sw.Glob.DBoundH.entD_aC (X : Fin n → ℝ) (S : Set ℂ) : EntD S (aC X) := by sorry
