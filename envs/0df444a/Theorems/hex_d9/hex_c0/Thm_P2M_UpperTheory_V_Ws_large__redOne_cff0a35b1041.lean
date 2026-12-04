-- Prove2me | Theorems.hex_d9.hex_c0.Thm_P2M_UpperTheory_V_Ws_large__redOne_cff0a35b1041
-- name    : P2M_UpperTheory_V_Ws_large__redOne_cff0a35b1041
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:22:21.075761+00:00
-- url     : https://prove2.me/theorems/d9c0c1a1-c0d6-5526-ac8d-d34e73c1272b
-- title:
--   P2 M Upper Theory V Ws large  red One cff0a35b1041: P2 M Upper Theory V Ws large  red One cff0a35b1041
-- statement:
--   The P2 M Upper Theory V Ws large  red One cff0a35b1041 construction uses the P2 M Upper Theory V Ws large  red One cff0a35b1041 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/RedOne.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/RedOne.lean#L12-L29

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_86.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RootVal
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_ce.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_RedOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem P2M_UpperTheory_V_Ws_large__redOne_cff0a35b1041 :
    ∀ {l : ℕ} [Fact l.Prime] (c : Coef l) (m : ℕ), l.Coprime m → ∀ x : c.Oˣ, x ^ m = 1 → residue c.O (x : c.O) = 1 → x = 1 := by sorry

alias «UpperTheory».«V».«Ws».«large₂».«redOne» := P2M_UpperTheory_V_Ws_large__redOne_cff0a35b1041
