-- Prove2me | Theorems.hex_4a.hex_8c.Thm_GlobalTheory_KZ_zetaElementsUnramifiedOrdinary_of_eulerSystem_inertia
-- name    : GlobalTheory.KZ.zetaElementsUnramifiedOrdinary_of_eulerSystem_inertia
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:47:33.860409+00:00
-- url     : https://prove2.me/theorems/4a8c2ef2-c78f-5ee4-bbff-64a7205d704b
-- title:
--   KZ: zeta Elements Unramified Ordinary of euler System inertia
-- statement:
--   The KZ construction uses the zeta Elements Unramified Ordinary of euler System inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ZetaElementsUnramifiedOrdinaryOfEulerSystemInert.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ZetaElementsUnramifiedOrdinaryOfEulerSystemInert.lean#L18-L18

import Mathlib
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_f7.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaElementsUnramifiedOrdinaryOfEulerSystemInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.zetaElementsUnramifiedOrdinary_of_eulerSystem_inertia (h : ZetaSysUr2) : ZetaUr := by sorry
