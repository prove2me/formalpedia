-- Prove2me | Theorems.hex_d2.hex_cb.Thm_UpperTheory_CBC_SConjSpaceCAux_cc_pInf_alg
-- name    : UpperTheory.CBC.SConjSpaceCAux.cc_pInf_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:26:30.329971+00:00
-- url     : https://prove2.me/theorems/d2cb08d2-e420-5931-abb3-1d529b01fbe9
-- title:
--   SConj Space CAux: cc p Inf alg
-- statement:
--   The SConj Space CAux construction uses the cc p Inf alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceC.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceC.lean#L75-L80

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_ae.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliOperatorAlgebraStableUnderComplexConj
import Definitions.hex_cc.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceC
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceCAux
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem UpperTheory.CBC.SConjSpaceCAux.cc_pInf_alg (τ : E →+* ℂ) (m : E) : cc τ (pInf E (algebraMap E (Ad E) m)) = τ m := by sorry
