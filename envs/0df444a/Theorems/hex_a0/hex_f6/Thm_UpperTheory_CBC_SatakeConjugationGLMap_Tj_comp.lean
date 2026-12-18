-- Prove2me | Theorems.hex_a0.hex_f6.Thm_UpperTheory_CBC_SatakeConjugationGLMap_Tj_comp
-- name    : UpperTheory.CBC.SatakeConjugationGLMap.Tj_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:16:59.431001+00:00
-- url     : https://prove2.me/theorems/a0f6d049-c2de-5fa8-917d-89c004965413
-- title:
--   Satake Conjugation GLMap: Tj comp
-- statement:
--   The Satake Conjugation GLMap construction uses the Tj comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L52-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L52-L76

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_4f.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1a.hex_f7.Thm_GlobalTheory_LFun_SplitTie_Tj_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeConjugationGLMap
variable {n : ℕ}

theorem UpperTheory.CBC.SatakeConjugationGLMap.Tj_comp {L1 L2 : Type} [Field L1] [Field L2] (κ : L1 →+* L2) (hκ : Function.Bijective κ)
    {O1 : Subring L1} {O2 : Subring L2} (hO : ∀ x, x ∈ O1 ↔ κ x ∈ O2) (ϖ : L1) (j : ℕ) :
    Formalism.UG.Tj ℂ n O2 (κ ϖ) j ∘ (glEquiv (n := n) κ hκ) = Formalism.UG.Tj ℂ n O1 ϖ j := by sorry
