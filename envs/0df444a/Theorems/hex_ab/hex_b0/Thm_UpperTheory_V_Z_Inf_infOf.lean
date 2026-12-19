-- Prove2me | Theorems.hex_ab.hex_b0.Thm_UpperTheory_V_Z_Inf_infOf
-- name    : UpperTheory.V.Z.Inf.infOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:13:14.381241+00:00
-- url     : https://prove2.me/theorems/abb05b4a-08f5-5eed-881f-824a2486035f
-- title:
--   Inf: inf Of
-- statement:
--   The Inf construction uses the inf Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/EventuallyUnr.lean#L131-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/EventuallyUnr.lean#L131-L179

import Definitions.hex_69.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_NormChar
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistDiscreteCsd
import Definitions.hex_8b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasInfCharGL
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_2e.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_EventuallyUnr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Inf
open InfinitesimalCharacterOf

theorem UpperTheory.V.Z.Inf.infOf : InfOf := by sorry
