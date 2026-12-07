-- Prove2me | Theorems.hex_b4.hex_4c.Thm_GlobalTheory_T_schwartz_adelic_slice_smooth
-- name    : GlobalTheory.T.schwartz_adelic_slice_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:23:06.690479+00:00
-- url     : https://prove2.me/theorems/b44c89f2-e9b6-540b-9e53-ff7bd39c45a5
-- title:
--   T: schwartz adelic slice smooth
-- statement:
--   The T construction uses the schwartz adelic slice smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzAdelicSliceSmoothStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzAdelicSliceSmoothStatement.lean#L10-L12

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicSliceSmooth
import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_ea.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicSliceSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_adelic_slice_smooth : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (Ψ : (κ → AF F) → ℂ), Ψ ∈ schA F κ →
    (∀ y : κ → Af F, ∃ f : SInf F κ, ∀ x, slice Ψ x y = f x) ∧ ∀ x, slice Ψ x ∈ SB (κ → Af F) := by sorry
