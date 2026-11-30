-- Prove2me | Theorems.hex_bd.hex_51.Thm_GlobalTheory_FiniteTwistInvariants_stdG_eq_span
-- name    : GlobalTheory.FiniteTwistInvariants.stdG_eq_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:58.098128+00:00
-- url     : https://prove2.me/theorems/bd51f375-3446-531c-bc89-0f62d4b6e46e
-- title:
--   Finite Twist Invariants: std G eq span
-- statement:
--   The Finite Twist Invariants construction uses the std G eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthInvariantsLtTop.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthInvariantsLtTop.lean#L118-L130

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

theorem GlobalTheory.FiniteTwistInvariants.stdG_eq_span (r : ℕ) :
    stdG O (FractionRing O) r = Submodule.span O (Set.range fun j : Fin r => (Pi.single j 1 : Fin r → FractionRing O)) := by sorry
