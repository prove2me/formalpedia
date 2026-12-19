-- Prove2me | Theorems.hex_d8.hex_84.Thm_PositivityTheory_Rg_BcB_F_Fok_Mu3_muExists
-- name    : PositivityTheory.Rg.BcB.F.Fok.Mu3.muExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:23:22.57129+00:00
-- url     : https://prove2.me/theorems/d8846a6d-d845-54fb-8e0d-01e2bfd4dd3f
-- title:
--   Mu3: mu Exists
-- statement:
--   The Mu3 construction uses the mu Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/QuadraticCharacterNorms/QuadCharNorm.lean#L24-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/QuadraticCharacterNorms/QuadCharNorm.lean#L24-L56

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleMemNsUnits
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_ea.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHeckeCharacterNormStatement
import Definitions.hex_19.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinityTypeUnitaryHeckeCharCMRestrictingToEtaStatement
import Definitions.hex_54.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_QuadraticCharacterSquare
import Definitions.hex_84.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_InertCharacterUnramified
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_QuadCharNorm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Fok PositivityTheory.Rg.BcB.F.Fok.Mu3
open GlobalTheory.MuExist

theorem PositivityTheory.Rg.BcB.F.Fok.Mu3.muExists : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E →
    ∃ (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e := by sorry
