-- Prove2me | Theorems.hex_b7.hex_15.Thm_P2M_GlobalTheory_RestAnyFactor_continuous_evalV__fb3ead37b7b3
-- name    : P2M_GlobalTheory_RestAnyFactor_continuous_evalV__fb3ead37b7b3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:18.402537+00:00
-- url     : https://prove2.me/theorems/b7151282-5337-5fa4-9150-99c707ec241d
-- title:
--   P2 M Global Theory Rest Any Factor continuous eval V  fb3ead37b7b3: P2 M Global Theory Rest Any Factor continuous eval V  fb3ead37b7b3
-- statement:
--   The P2 M Global Theory Rest Any Factor continuous eval V  fb3ead37b7b3 construction uses the P2 M Global Theory Rest Any Factor continuous eval V  fb3ead37b7b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSingleV.lean#L56-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSingleV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.RestAnyFactor
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_RestAnyFactor_continuous_evalV__fb3ead37b7b3 (v : Pl F) : Continuous (evalV F v) := by sorry

alias «GlobalTheory».«RestAnyFactor».«continuous_evalV'» := P2M_GlobalTheory_RestAnyFactor_continuous_evalV__fb3ead37b7b3
