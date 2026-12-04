-- Prove2me | Theorems.hex_ae.hex_3f.Thm_P2M_GlobalTheory_SplitLift_proj___83610f66ea41
-- name    : P2M_GlobalTheory_SplitLift_proj___83610f66ea41
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:24:38.336251+00:00
-- url     : https://prove2.me/theorems/ae3f831c-4746-5419-aac4-356081fa01fe
-- title:
--   P2 M Global Theory Split Lift proj   83610f66ea41: P2 M Global Theory Split Lift proj   83610f66ea41
-- statement:
--   The P2 M Global Theory Split Lift proj   83610f66ea41 construction uses the P2 M Global Theory Split Lift proj   83610f66ea41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L220-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq.lean#L220-L224

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem P2M_GlobalTheory_SplitLift_proj___83610f66ea41 (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0)
    (q : s.v.adicCompletion L⁺ × s.v.adicCompletion L⁺ × AL L) : s.proj (θ s δ d hd hr q) = q.1 := by sorry

alias «GlobalTheory».«SplitLift».«proj_θ» := P2M_GlobalTheory_SplitLift_proj___83610f66ea41
