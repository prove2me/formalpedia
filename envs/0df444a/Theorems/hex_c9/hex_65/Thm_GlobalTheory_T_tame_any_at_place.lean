-- Prove2me | Theorems.hex_c9.hex_65.Thm_GlobalTheory_T_tame_any_at_place
-- name    : GlobalTheory.T.tame_any_at_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:29:55.370297+00:00
-- url     : https://prove2.me/theorems/c9655058-98b8-53c5-a1cc-8151fa0fb59f
-- title:
--   T: tame any at place
-- statement:
--   The T construction uses the tame any at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameAnyAtPlaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameAnyAtPlaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tame_any_at_place : ∀ D : D7, GalAway D → FrobDense D → ∀ (i : D.nd.Loc) (π : D.naut.CG D.R.r) (ρ : G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O i)), D.naut.csd π → D.naut.ralg π → FullLab D [⟨D.R.r, π, 1⟩] → IsRepOfSig D.nd D.naut i [⟨D.R.r, π, 1⟩] ρ → ∀ k : Fin 2, D.nd.l i ≠ D.host.g k → ∀ v : D.nd.PlG k, TameAnyAt D i [⟨D.R.r, π, 1⟩] ρ k (D.naut.plGw k v) := by sorry
