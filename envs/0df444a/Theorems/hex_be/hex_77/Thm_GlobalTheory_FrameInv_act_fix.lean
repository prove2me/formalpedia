-- Prove2me | Theorems.hex_be.hex_77.Thm_GlobalTheory_FrameInv_act_fix
-- name    : GlobalTheory.FrameInv.act_fix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:36:57.702074+00:00
-- url     : https://prove2.me/theorems/be77c665-e954-5251-bf7e-0ba5c2459c3a
-- title:
--   Frame Inv: act fix
-- statement:
--   The Frame Inv construction uses the act fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulMemOfTwistedInvariantModLattice.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulMemOfTwistedInvariantModLattice.lean#L16-L21

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_07.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBallStatement
import Definitions.hex_45.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulMemOfTwistedInvariantModLattice
import Theorems.hex_1d.hex_9c.Thm_GlobalTheory_CycCoinv_act_fix
import Theorems.hex_8f.hex_ef.Thm_GlobalTheory_CycPerturb_act_fix
import Theorems.hex_5e.hex_b6.Thm_GlobalTheory_Cyc_TateS_act_fix
import Theorems.hex_ec.hex_0b.Thm_GlobalTheory_CyclotomicTowerSubgroupInclusions_act_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.FrameInv
variable {l : ℕ} [Fact l.Prime] {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)}
  {χ : GQ l →* ℚ_[l]ˣ}

theorem GlobalTheory.FrameInv.act_fix (ha : IsActC act) {F : IntermediateField ℚ_[l] (Om l)} {g : GQ l}
    (hg : g ∈ F.fixingSubgroup) {y : PadicComplex l} (hy : y ∈ inC F) : act g y = y := by sorry
