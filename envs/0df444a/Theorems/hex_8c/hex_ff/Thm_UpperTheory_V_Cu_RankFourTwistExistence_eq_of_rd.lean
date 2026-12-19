-- Prove2me | Theorems.hex_8c.hex_ff.Thm_UpperTheory_V_Cu_RankFourTwistExistence_eq_of_rd
-- name    : UpperTheory.V.Cu.RankFourTwistExistence.eq_of_rd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:57:09.077+00:00
-- url     : https://prove2.me/theorems/8cfff410-3c5c-5977-a8c0-422cc6029e50
-- title:
--   Rank Four Twist Existence: eq of rd
-- statement:
--   The Rank Four Twist Existence construction uses the eq of rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/EqOfRd.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/EqOfRd.lean#L41-L44

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_75.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSquareRootCharacter
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_f1.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_EqOfRd
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourTwistExistence

theorem UpperTheory.V.Cu.RankFourTwistExistence.eq_of_rd {l : ℕ} [Fact l.Prime] {c : Coef l} {x y : c.Oˣ} {m : ℕ} (hm : l.Coprime m) (hx : x ^ m = 1)
    (hy : y ^ m = 1) (h : _root_.UpperTheory.V.Cu.RankFourTwistExistence.rd c x = _root_.UpperTheory.V.Cu.RankFourTwistExistence.rd c y) : x = y := by sorry
