-- Prove2me | Theorems.hex_6e.hex_d3.Thm_GlobalTheory_ParamLabel_Labels_three_iff
-- name    : GlobalTheory.ParamLabel.Labels.three_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:21:06.182684+00:00
-- url     : https://prove2.me/theorems/6ed3744b-b3b4-5455-989e-aa89ce10e0d6
-- title:
--   Labels: three iff
-- statement:
--   The Labels construction uses the three iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeToPartFrob.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeToPartFrob.lean#L63-L71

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp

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

theorem GlobalTheory.ParamLabel.Labels.three_iff (h : Labels L s x f) {χ : (ZMod p)ˣ →* ℂˣ} {a : (ZMod p)ˣ} (ha : LabelsTame L χ a)
    {l : ℕ} (hl : l.Prime) :
    (∀ c, ¬ CongrMod l (cycChar s c) (χ.comp (baseNorm p r.factorial))) ↔
      ∀ z ∈ Formalism.CyclotomicNorms.rootsBar f, Formalism.CyclotomicNorms.primeToPart l z ≠
        Formalism.CyclotomicNorms.primeToPart l (algebraMap (ZMod p) (Fbar p) (a : ZMod p)) := by sorry
