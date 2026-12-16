-- Prove2me | Theorems.hex_77.hex_62.Thm_GlobalTheory_LiftInterp_castFrame_symm_cast
-- name    : GlobalTheory.LiftInterp.castFrame_symm_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:43:04.994209+00:00
-- url     : https://prove2.me/theorems/776225cd-e3df-52ff-bf70-1d31e44247b4
-- title:
--   Lift Interp: cast Frame symm cast
-- statement:
--   The Lift Interp construction uses the cast Frame symm cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormNonzeroAtOneLift.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCuspFormNonzeroAtOneLift.lean#L58-L60

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUpperLevelSubgroupComponentStatement
import Definitions.hex_77.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelIsUnitaryStabiliserBothLatticesStatement
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallySplitPrimeUpperLevelUnipotentStatement
import Definitions.hex_57.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperLevelTrivialDefiniteNoContractionStatement
import Definitions.hex_2f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefiniteStatement
import Definitions.hex_0c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeBallNoContractionUnitaryUpperLevelStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitInterpolationDetWeightFreeBallIndefiniteStatement
import Definitions.hex_3e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormNonzeroAtOneLift
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.LiftInterp

theorem GlobalTheory.LiftInterp.castFrame_symm_cast {E : Type} [Field E] {r : ℕ} {Ψ Ψ' : Finset (E →+* ℂ)} (h : Ψ = Ψ')
    (y : Frame Ψ r) : castFrame h.symm (castFrame h y) = y := by sorry
