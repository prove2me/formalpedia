-- Prove2me | Theorems.hex_af.hex_3c.Thm_GlobalTheory_FinWeil_AdelicChar_embT_conj
-- name    : GlobalTheory.FinWeil.AdelicChar.embT_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:43.986264+00:00
-- url     : https://prove2.me/theorems/af3c35f2-f081-5abc-8a83-21b8ccb21f56
-- title:
--   Adelic Char: emb T conj
-- statement:
--   The Adelic Char construction uses the emb T conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteAdeleExtendedCharacterOfCurve.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteAdeleExtendedCharacterOfCurve.lean#L34-L41

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteAdeleExtendedCharacterOfCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
open GlobalTheory GlobalTheory.FinWeil GlobalTheory.FinWeil.AdelicChar
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)

theorem GlobalTheory.FinWeil.AdelicChar.embT_conj (τ : D.what₂.Tau) (a : D.host.E) :
    embT D τ (D.host.conj a) = (starRingEnd ℂ) (embT D τ a) := by sorry
