-- Prove2me | Theorems.hex_a6.hex_1a.Thm_GlobalTheory_ThKBasic_thetaBasic
-- name    : GlobalTheory.ThKBasic.thetaBasic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:54:20.67014+00:00
-- url     : https://prove2.me/theorems/a61aa920-76ae-59aa-938e-1faaac3bd547
-- title:
--   Th KBasic: theta Basic
-- statement:
--   The Th KBasic construction uses the theta Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaBasicProperties.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaBasicProperties.lean#L15-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSumStatement
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumInvariantRationalUnitaryStatement
import Definitions.hex_f0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowthHeightStatement
import Definitions.hex_e9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicProperties
import Theorems.hex_1e.hex_96.Thm_Formalism_HermitianLatticesTheory_thetaBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.ThKBasic

theorem GlobalTheory.ThKBasic.thetaBasic : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.ThetaBasic := by sorry
