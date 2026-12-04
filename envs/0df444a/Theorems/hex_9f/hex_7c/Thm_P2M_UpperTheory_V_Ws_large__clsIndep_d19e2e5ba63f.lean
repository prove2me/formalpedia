-- Prove2me | Theorems.hex_9f.hex_7c.Thm_P2M_UpperTheory_V_Ws_large__clsIndep_d19e2e5ba63f
-- name    : P2M_UpperTheory_V_Ws_large__clsIndep_d19e2e5ba63f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:23:22.938483+00:00
-- url     : https://prove2.me/theorems/9f7c483c-eeee-5f30-8e51-4daf005d9a95
-- title:
--   P2 M Upper Theory V Ws large  cls Indep d19e2e5ba63f: P2 M Upper Theory V Ws large  cls Indep d19e2e5ba63f
-- statement:
--   The P2 M Upper Theory V Ws large  cls Indep d19e2e5ba63f construction uses the P2 M Upper Theory V Ws large  cls Indep d19e2e5ba63f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/ClsIndep.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/ClsIndep.lean#L28-L39

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_86.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RootVal
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_29.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_ClsIndep
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem P2M_UpperTheory_V_Ws_large__clsIndep_d19e2e5ba63f :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (M N : ℕ) [NeZero M] [NeZero N], M.Coprime N → ∀ a : (ZMod M)ˣ,
      ∃ g : G ℚ Ω, _root_.UpperTheory.V.Chr.cls ℚ Ω M g = a ∧ ∀ (N' : ℕ) [NeZero N'], N' ∣ N → _root_.UpperTheory.V.Chr.cls ℚ Ω N' g = 1 := by sorry

alias «UpperTheory».«V».«Ws».«large₂».«clsIndep» := P2M_UpperTheory_V_Ws_large__clsIndep_d19e2e5ba63f
