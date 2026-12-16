-- Prove2me | Theorems.hex_7a.hex_da.Thm_PositivityTheory_Rg_Sw_Glob_SchDH_matL_mul
-- name    : PositivityTheory.Rg.Sw.Glob.SchDH.matL_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:12:00.360767+00:00
-- url     : https://prove2.me/theorems/7adae26a-2ab4-590e-9b8b-2f318c3844b5
-- title:
--   Sch DH: mat L mul
-- statement:
--   The Sch DH construction uses the mat L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/MatLApply.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/MatLApply.lean#L28-L31

import Definitions.hex_bf.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_NormIterFstComp
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_MatLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MvPolynomial Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.SchDH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.SchDH.matL_mul (M N : Matrix (Fin m) (Fin m) ℂ) (y : Fin m → Fin n → ℂ) : matL (M * N) y = matL M (matL N y) := by sorry
