-- Prove2me | Theorems.hex_52.hex_0c.Thm_GlobalTheory_IdeleTensorParts_smul_eq_zero_iff
-- name    : GlobalTheory.IdeleTensorParts.smul_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:38.934257+00:00
-- url     : https://prove2.me/theorems/520c1fba-ffe7-541f-b00d-cbaa12d559e2
-- title:
--   Idele Tensor Parts: smul eq zero iff
-- statement:
--   The Idele Tensor Parts construction uses the smul eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesAtInfiniteFiniteIff.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesAtInfiniteFiniteIff.lean#L17-L19

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAtInfiniteFiniteIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped nonZeroDivisors TensorProduct
open scoped GroundTheory.Global.AdeleBaseChange
open GlobalTheory GlobalTheory.IdeleTensorParts
open GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IdeleTensorParts.smul_eq_zero_iff (u : AF F) (z : AE F E) :
    u • z = 0 ↔ algebraMap (AF F) (AdeleRing (𝓞 E) E) u * adeleTensorAlgEquivLeft F E z = 0 := by sorry
