-- Prove2me | Theorems.hex_7f.hex_8d.Thm_GlobalTheory_GLq_CuspMultisetCount_degL_toList
-- name    : GlobalTheory.GLq.CuspMultisetCount.degL_toList
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:44:49.320641+00:00
-- url     : https://prove2.me/theorems/7f8dd1cf-83f0-5979-8b1a-44e1831acf11
-- title:
--   Cusp Multiset Count: deg L to List
-- statement:
--   The Cusp Multiset Count construction uses the deg L to List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLe.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLe.lean#L16-L20

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGenericConstituentHarishChandraCuspidalStatement
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardGenericIrreducibleCharactersGLnLeStatement
import Definitions.hex_7a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCuspidalMultisetsTotalDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.CuspMultisetCount

theorem GlobalTheory.GLq.CuspMultisetCount.degL_toList {g : ℕ} [Fact g.Prime] (M : Multiset (Pc g)) :
    degL M.toList = (M.map fun p => p.1).sum := by sorry
