-- Prove2me | Theorems.hex_66.hex_5f.Thm_GlobalTheory_DarbouxDenom_incM_zero
-- name    : GlobalTheory.DarbouxDenom.incM_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:04.484484+00:00
-- url     : https://prove2.me/theorems/665f39b7-e78b-552b-a225-db4b45b47610
-- title:
--   Darboux Denom: inc M zero
-- statement:
--   The Darboux Denom construction uses the inc M zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelRankOneBoundedDenominator.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelRankOneBoundedDenominator.lean#L18-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelRankOneBoundedDenominator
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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DarbouxDenom

theorem GlobalTheory.DarbouxDenom.incM_zero {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {m n : Type} :
    incM F (0 : Matrix m n E) = 0 := by sorry
