-- Prove2me | Theorems.hex_d1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HermLine_zcomb_isConjInvariantH_0c799ed33455
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HermLine_zcomb_isConjInvariantH_0c799ed33455
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:16.875702+00:00
-- url     : https://prove2.me/theorems/d1001080-f68f-5feb-888d-4ebd7e202c09
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Herm Line zcomb is Conj Invariant H 0c799ed33455: P2 M Ground Theory Heights  Heights Hilbert Samuel Herm Line zcomb is Conj Invariant H 0c799ed33455
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Herm Line zcomb is Conj Invariant H 0c799ed33455 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Herm Line zcomb is Conj Invariant H 0c799ed33455 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L21-L24

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ef.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaSection
import Definitions.hex_6b.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionProduct
import Definitions.hex_ac.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbSemipos
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_49.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombLimit
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HermLine_zcomb_isConjInvariantH_0c799ed33455 {A B : HermLine ι} (hA : IsConjInvariantH A) (hB : IsConjInvariantH B)
    (p q : ℤ) : IsConjInvariantH (HermLine.zcomb A B p q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HermLine».«zcomb_isConjInvariantH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HermLine_zcomb_isConjInvariantH_0c799ed33455
