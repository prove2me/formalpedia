-- Prove2me | Theorems.hex_92.hex_63.Thm_GlobalTheory_SelfDualFrame_eq_top_of_dual
-- name    : GlobalTheory.SelfDualFrame.eq_top_of_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:39:34.509615+00:00
-- url     : https://prove2.me/theorems/92635d45-9a17-5fe7-8fec-396c39a9e8ad
-- title:
--   Self Dual Frame: eq top of dual
-- statement:
--   The Self Dual Frame construction uses the eq top of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDualFamilyInSelfDualLattice.lean#L24-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDualFamilyInSelfDualLattice.lean#L24-L86

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualFamilyInSelfDualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SelfDualFrame
variable {E : Type} [CommRing E] (O : Subring E)

theorem GlobalTheory.SelfDualFrame.eq_top_of_dual
    (hQ : ∀ J : Ideal O, (∀ d : E, (∀ j ∈ J, d * (j : E) ∈ O) → d ∈ O) → J = ⊤) :
    ∀ (n : ℕ) (I : Submodule O (Fin n → O)),
      (∀ c : Fin n → E, (∀ x ∈ I, ∑ i, c i * (x i : E) ∈ O) → ∀ i, c i ∈ O) → I = ⊤ := by sorry
