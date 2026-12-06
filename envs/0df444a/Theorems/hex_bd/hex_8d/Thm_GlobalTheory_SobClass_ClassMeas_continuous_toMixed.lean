-- Prove2me | Theorems.hex_bd.hex_8d.Thm_GlobalTheory_SobClass_ClassMeas_continuous_toMixed
-- name    : GlobalTheory.SobClass.ClassMeas.continuous_toMixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:12:09.948791+00:00
-- url     : https://prove2.me/theorems/bd8d3050-2b52-5ae7-8546-3f8e60e95ef3
-- title:
--   Class Meas: continuous to Mixed
-- statement:
--   The Class Meas construction uses the continuous to Mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurablePeriodicArchRestriction.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurablePeriodicArchRestriction.lean#L73-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurablePeriodicArchRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass GlobalTheory.SobClass.ClassMeas
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SobClass.ClassMeas.continuous_toMixed : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by sorry
