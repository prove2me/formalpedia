-- Prove2me | Theorems.hex_64.hex_ec.Thm_GlobalTheory_ParamLabel_Labels_two_iff
-- name    : GlobalTheory.ParamLabel.Labels.two_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:21:05.032236+00:00
-- url     : https://prove2.me/theorems/64ecdaac-dcc8-5b0c-990b-0c3a2a89e5f7
-- title:
--   Labels: two iff
-- statement:
--   The Labels construction uses the two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeToPartFrob.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeToPartFrob.lean#L55-L61

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_fb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFieldCharacterLabelsCompatNormPowInvStatement
import Definitions.hex_84.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledCharactersEqAndCongrPrimeToPartStatement
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitRootPolynomialFactorizationStatement
import Definitions.hex_42.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeDivisorsProdDistinctMonicIrreducibleStatement
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharIsCuspidalOfMinpolyOfParamStatement
import Definitions.hex_11.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInducedTypeCharEqProductListStatement
import Definitions.hex_df.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToPartFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
open GlobalTheory GlobalTheory.ParamLabel
variable {p : ℕ} [Fact p.Prime]
variable {L : GlobalTheory.GLq.LabelDatum p} {r : ℕ} {s : SSParam p ℂ r} {x : Cyc s.1 → Fbar p} {f : (ZMod p)[X]}

theorem GlobalTheory.ParamLabel.Labels.two_iff (h : Labels L s x f) (hs : Squarefree f) {l : ℕ} (hl : l.Prime) :
    (∀ y y', y ≠ y' → ¬ CongrMod l (rootChar s y) (rootChar s y')) ↔
      ∀ z ∈ Formalism.CyclotomicNorms.rootsBar f, ∀ z' ∈ Formalism.CyclotomicNorms.rootsBar f, Formalism.CyclotomicNorms.primeToPart l z = Formalism.CyclotomicNorms.primeToPart l z' → z = z' := by sorry
