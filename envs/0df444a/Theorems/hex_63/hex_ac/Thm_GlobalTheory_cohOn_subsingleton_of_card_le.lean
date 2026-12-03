-- Prove2me | Theorems.hex_63.hex_ac.Thm_GlobalTheory_cohOn_subsingleton_of_card_le
-- name    : GlobalTheory.cohOn.subsingleton_of_card_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:04.839758+00:00
-- url     : https://prove2.me/theorems/63ac9513-2ee9-5287-8a05-a122f23318d0
-- title:
--   coh On: subsingleton of card le
-- statement:
--   The coh On construction uses the subsingleton of card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L93-L97

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}

theorem GlobalTheory.cohOn.subsingleton_of_card_le [Fintype ι] (hc : V ≤ ⨆ i, U i)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (cechOpen V U s))
    (F : X.Modules) [F.IsQuasicoherent] {n : ℕ} (hn : Fintype.card ι ≤ n) :
    Subsingleton (cohOn F V n) := by sorry
