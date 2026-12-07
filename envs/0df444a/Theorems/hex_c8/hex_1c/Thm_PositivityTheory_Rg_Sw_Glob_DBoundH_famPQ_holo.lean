-- Prove2me | Theorems.hex_c8.hex_1c.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_famPQ_holo
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundH.famPQ_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:32:51.865003+00:00
-- url     : https://prove2.me/theorems/c81c62d5-7e44-5c00-af95-aee266ba57ba
-- title:
--   DBound H: fam PQ holo
-- statement:
--   The DBound H construction uses the fam PQ holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L105-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L105-L128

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.Rg.Sw.Glob.DBoundH.famPQ_holo {m n : ℕ} (ε : Fin m → Bool) (t c : ℝ) (e : ℤ) (p q : ℕ) (X : Fin n → ℝ) (y : GR n)
    (u : Fin m → Fin n → ℂ) : DifferentiableOn ℂ (fun z => famPQ ε t c e p q y X z u) (stripS X) := by sorry
