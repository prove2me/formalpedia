-- Prove2me | Theorems.hex_89.hex_1e.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_bf_injective
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocAH.bf_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:25:29.241654+00:00
-- url     : https://prove2.me/theorems/891ed85e-3162-5970-b24c-257458a0f88b
-- title:
--   Gen Fin Loc AH: bf injective
-- statement:
--   The Gen Fin Loc AH construction uses the bf injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocA.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocA.lean#L28-L32

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_37.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocAH.bf_injective : Function.Injective (bf : Matrix (Fin (n + n)) (Fin (n + n)) R → _) := by sorry
