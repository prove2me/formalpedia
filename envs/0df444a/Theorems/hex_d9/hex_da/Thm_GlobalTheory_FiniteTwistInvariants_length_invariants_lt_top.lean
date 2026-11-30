-- Prove2me | Theorems.hex_d9.hex_da.Thm_GlobalTheory_FiniteTwistInvariants_length_invariants_lt_top
-- name    : GlobalTheory.FiniteTwistInvariants.length_invariants_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:32:58.998751+00:00
-- url     : https://prove2.me/theorems/d9da2b5f-0071-599a-9505-2747b48a4c65
-- title:
--   Finite Twist Invariants: length invariants lt top
-- statement:
--   The Finite Twist Invariants construction uses the length invariants lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthInvariantsLtTop.lean#L136-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthInvariantsLtTop.lean#L136-L175

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInvariantsLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.FiniteTwistInvariants
variable {O : Type} [CommRing O] [IsDomain O]

theorem GlobalTheory.FiniteTwistInvariants.length_invariants_lt_top [IsDiscreteValuationRing O] {Γ Γ' : Type} [Group Γ] [Group Γ'] {r : ℕ}
    (M : Γ →* Matrix (Fin r) (Fin r) O) (f : Γ' →* Γ)
    (hker : ∀ v : Fin r → O, (∀ g, (M (f g)).mulVec v = v) → v = 0) :
    Module.length O ↥(Representation.invariants ((WKG M).comp f)) < ⊤ := by sorry
