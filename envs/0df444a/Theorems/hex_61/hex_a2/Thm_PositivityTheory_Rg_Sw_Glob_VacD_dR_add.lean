-- Prove2me | Theorems.hex_61.hex_a2.Thm_PositivityTheory_Rg_Sw_Glob_VacD_dR_add
-- name    : PositivityTheory.Rg.Sw.Glob.VacD.dR_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:20.458486+00:00
-- url     : https://prove2.me/theorems/61a28f24-e36f-59f2-8ab1-dafff156a11a
-- title:
--   Vac D: d R add
-- statement:
--   The Vac D construction uses the d R add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DRConjTranspose.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DRConjTranspose.lean#L21-L22

import Definitions.hex_bd.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
import Definitions.hex_7a.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DRConjTranspose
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacD
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.VacD.dR_add (β β' : Fin n → ℝ) : dR β + dR β' = dR (fun j => β j + β' j) := by sorry
