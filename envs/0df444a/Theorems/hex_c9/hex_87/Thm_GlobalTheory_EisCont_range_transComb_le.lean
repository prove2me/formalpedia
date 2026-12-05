-- Prove2me | Theorems.hex_c9.hex_87.Thm_GlobalTheory_EisCont_range_transComb_le
-- name    : GlobalTheory.EisCont.range_transComb_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:06:22.607535+00:00
-- url     : https://prove2.me/theorems/c9878954-5e66-5ebd-bc11-1cc8badb6683
-- title:
--   Eis Cont: range trans Comb le
-- statement:
--   The Eis Cont construction uses the range trans Comb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedKFiniteFiniteDimensional.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InducedKFiniteFiniteDimensional.lean#L39-L45

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.EisCont

theorem GlobalTheory.EisCont.range_transComb_le {G : Type} [Group G] (K : Subgroup G) (φ : G → ℂ) :
    LinearMap.range (transComb K φ) ≤ kSpan K φ := by sorry
