-- Prove2me | Theorems.hex_60.hex_b0.Thm_GlobalTheory_TateTop_isCoc_cob
-- name    : GlobalTheory.TateTop.isCoc_cob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:30:35.162735+00:00
-- url     : https://prove2.me/theorems/60b050db-8baf-5529-be95-fa76a74450f3
-- title:
--   Tate Top: is Coc cob
-- statement:
--   The Tate Top construction uses the is Coc cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L109-L115

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}

theorem GlobalTheory.TateTop.isCoc_cob [ContinuousMul G] (hχ : Continuous fun g => (χ g : ℤ_[l]))
    (hM : ∀ m : M, (l : ℤ_[l]) ^ r • m = 0) {b : G → M} (hb : IsLocallyConstant b) :
    IsCoc χ (cob χ b) := by sorry
