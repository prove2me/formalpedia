-- Prove2me | Theorems.hex_79.hex_80.Thm_P2M_GlobalTheory_K4_TwistClauses_continuous_cycBar__51a190d3f15f
-- name    : P2M_GlobalTheory_K4_TwistClauses_continuous_cycBar__51a190d3f15f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T18:25:32.712089+00:00
-- url     : https://prove2.me/theorems/79808a18-0855-51f5-82db-bffe19850954
-- title:
--   P2 M Global Theory K4 Twist Clauses continuous cyc Bar  51a190d3f15f: P2 M Global Theory K4 Twist Clauses continuous cyc Bar  51a190d3f15f
-- statement:
--   The P2 M Global Theory K4 Twist Clauses continuous cyc Bar  51a190d3f15f construction uses the P2 M Global Theory K4 Twist Clauses continuous cyc Bar  51a190d3f15f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormEqOneOfIsUnitToZModPow.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormEqOneOfIsUnitToZModPow.lean#L108-L110

import Mathlib
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_f9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUse
import Definitions.hex_de.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEqOneOfIsUnitToZModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TwistClauses
variable {l : ℕ} [hl : Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem P2M_GlobalTheory_K4_TwistClauses_continuous_cycBar__51a190d3f15f : Continuous (cycBar ℚ Ω l) := by sorry

alias «GlobalTheory».«K4».«TwistClauses».«continuous_cycBar'» := P2M_GlobalTheory_K4_TwistClauses_continuous_cycBar__51a190d3f15f
