-- Prove2me | Theorems.hex_90.hex_5b.Thm_UpperTheory_exists_local_first_order_lifts
-- name    : UpperTheory.exists_local_first_order_lifts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:14:12.372486+00:00
-- url     : https://prove2.me/theorems/905b58a3-99f7-52c6-a093-ad78aeb393f1
-- title:
--   Upper Theory: exists local first order lifts
-- statement:
--   The Upper Theory construction uses the exists local first order lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsLocalFirstOrderLifts.lean#L188-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExistsLocalFirstOrderLifts.lean#L188-L218

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompSelf
import Definitions.hex_c7.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsLocalFirstOrderLifts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.exists_local_first_order_lifts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ Y : D.T → M4 c.O, (∀ v, Y v ∈ sp4 c.O) → ∃ ρ : ∀ v : D.T, Lift c.O (D.rbarAt v) (DualNumber c.O), D.LocEqs ρ ∧ ∀ (v : D.T) (g : D.Gp v) (a b : Fin 4), ((ρ v).hom g a b).fst = D.r0 g a b ∧ ((ρ v).hom g a b).snd = (Y v * D.r0 g - D.r0 g * Y v) a b := by sorry
