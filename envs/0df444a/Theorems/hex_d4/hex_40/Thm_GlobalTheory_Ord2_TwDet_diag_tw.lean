-- Prove2me | Theorems.hex_d4.hex_40.Thm_GlobalTheory_Ord2_TwDet_diag_tw
-- name    : GlobalTheory.Ord2.TwDet.diag_tw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:39:32.212709+00:00
-- url     : https://prove2.me/theorems/d440c211-80cb-5109-bacd-566a0a4656b3
-- title:
--   Tw Det: diag tw
-- statement:
--   The Tw Det construction uses the diag tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/AdmissibleTwistByDet.lean#L458-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/AdmissibleTwistByDet.lean#L458-L468

import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_92.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdmissibleOfTypeII
import Definitions.hex_8f.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsUnitPowNe
import Definitions.hex_06.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatLoc
import Definitions.hex_18.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ClsEqOne
import Definitions.hex_cb.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_KwAbs
import Definitions.hex_b6.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_AdmissibleTwistByDet
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TwDet
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.TwDet.diag_tw {W : R2 Ω l} {H : Subgroup (G ℚ Ω)} {χ : Fin 2 → G ℚ Ω →* (Qbar l)ˣ} (h : IsDiagOn W H χ) :
    IsDiagOn (tw W (dt W)) H (fun i => χ i * χ 0 * χ 1) := by sorry
