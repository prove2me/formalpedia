-- Prove2me | Theorems.hex_5e.hex_c7.Thm_P2M_UpperTheory_V_Ws_large__eltTwo_028d65576f82
-- name    : P2M_UpperTheory_V_Ws_large__eltTwo_028d65576f82
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:40:31.612488+00:00
-- url     : https://prove2.me/theorems/5ec7d46b-288c-5aac-a706-5386d39c671e
-- title:
--   P2 M Upper Theory V Ws large  elt Two 028d65576f82: P2 M Upper Theory V Ws large  elt Two 028d65576f82
-- statement:
--   The P2 M Upper Theory V Ws large  elt Two 028d65576f82 construction uses the P2 M Upper Theory V Ws large  elt Two 028d65576f82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/EltTwo.lean#L31-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/EltTwo.lean#L31-L55

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_86.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RootVal
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_00.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_EltTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem P2M_UpperTheory_V_Ws_large__eltTwo_028d65576f82 :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), Ctx3 D → ∃ g ∈ D.Ip 2, D.ξ g = -1 ∧ D.ψ g = 1 ∧ D.om g = 1 := by sorry

alias «UpperTheory».«V».«Ws».«large₂».«eltTwo» := P2M_UpperTheory_V_Ws_large__eltTwo_028d65576f82
