-- Prove2me | Theorems.hex_76.hex_b6.Thm_UpperTheory_V_GradeZeroInterpolatingElement_tanLz
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.tanLz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:42.893608+00:00
-- url     : https://prove2.me/theorems/76b6c6cd-f386-5060-be71-e0d6a2e622c0
-- title:
--   Grade Zero Interpolating Element: tan Lz
-- statement:
--   The Grade Zero Interpolating Element construction uses the tan Lz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SpWApply.lean#L61-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SpWApply.lean#L61-L150

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SpWApply
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.tanLz :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → (∀ z ∈ D.tanSet l (fun _ _ _ ρ => D.eqL ρ) (-wPs), ∃ a m : c.O, a ≠ 0 ∧ ∀ g : D.Gp l, a • z g = (((D.Psi⁻¹ g : c.Oˣ) : c.O) * m - m) • Xm c.O) ∧ ∀ z ∈ D.tanSet l (fun _ _ _ ρ => D.eqL ρ) 0, ∀ g : D.Gp l, (g : G ℚ Ω) ∈ D.Ip l → z g = 0 := by sorry
