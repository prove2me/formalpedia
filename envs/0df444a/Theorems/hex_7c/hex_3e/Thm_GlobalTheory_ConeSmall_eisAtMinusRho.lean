-- Prove2me | Theorems.hex_7c.hex_3e.Thm_GlobalTheory_ConeSmall_eisAtMinusRho
-- name    : GlobalTheory.ConeSmall.eisAtMinusRho
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:10:51.09531+00:00
-- url     : https://prove2.me/theorems/7c3e41c9-192a-57ca-99ee-1d46a3655b14
-- title:
--   Cone Small: eis At Minus Rho
-- statement:
--   The Cone Small construction uses the eis At Minus Rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinAtMinusRho.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinAtMinusRho.lean#L95-L96

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_4a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingStatement
import Definitions.hex_22.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyUniformModerateGrowth
import Definitions.hex_aa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRhoOfCore
import Definitions.hex_d1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingAltBis
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.ConeSmall.eisAtMinusRho : GlobalTheory.ThK.KP → GlobalTheory.ConeSmall.EisAtMinusRho := by sorry
