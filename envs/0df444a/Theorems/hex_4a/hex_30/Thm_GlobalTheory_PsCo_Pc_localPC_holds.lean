-- Prove2me | Theorems.hex_4a.hex_30.Thm_GlobalTheory_PsCo_Pc_localPC_holds
-- name    : GlobalTheory.PsCo.Pc.localPC_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:02.599537+00:00
-- url     : https://prove2.me/theorems/4a30d413-8424-5ea9-ba7d-84ef63a107ab
-- title:
--   Pc: local PC holds
-- statement:
--   The Pc construction uses the local PC holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPseudoCoefficientExistenceUnitaryGroup.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPseudoCoefficientExistenceUnitaryGroup.lean#L21-L25

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_13.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfConstOfTendsto
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuPowLambdaProductCoeffMuVariablePencilEmbedding
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StProfileHolds
import Definitions.hex_b0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCutFnIteratedDerivScale
import Definitions.hex_66.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffIter
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFamF
import Definitions.hex_fb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupport
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbIntAdSpanEqZero
import Definitions.hex_82.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StOrbCpt
import Definitions.hex_64.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfConj
import Definitions.hex_3a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumInnerIntegralEq
import Definitions.hex_e8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StTrAd
import Definitions.hex_a6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactPseudoCoefficientDataStatement
import Definitions.hex_c8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPseudoCoefficientExistenceUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc

theorem GlobalTheory.PsCo.Pc.localPC_holds : LocalPC := by sorry
