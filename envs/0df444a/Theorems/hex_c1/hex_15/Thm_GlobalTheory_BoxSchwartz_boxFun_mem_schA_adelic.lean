-- Prove2me | Theorems.hex_c1.hex_15.Thm_GlobalTheory_BoxSchwartz_boxFun_mem_schA_adelic
-- name    : GlobalTheory.BoxSchwartz.boxFun_mem_schA_adelic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:44:33.531838+00:00
-- url     : https://prove2.me/theorems/c11569a4-5932-567f-a737-ba442db8f145
-- title:
--   Box Schwartz: box Fun mem sch A adelic
-- statement:
--   The Box Schwartz construction uses the box Fun mem sch A adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProductSchwartzAdelic.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorProductSchwartzAdelic.lean#L13-L17

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelic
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
open GlobalTheory GlobalTheory.BoxSchwartz

theorem GlobalTheory.BoxSchwartz.boxFun_mem_schA_adelic :
    ∀ (F : Type) [Field F] [NumberField F] (κ κ' : Type) [Fintype κ] [Fintype κ'] (Φ₁ : (κ → AF F) → ℂ) (Φ₂ : (κ' → AF F) → ℂ),
    Φ₁ ∈ schA F κ → Φ₂ ∈ schA F κ' → boxFun Φ₁ Φ₂ ∈ schA F (κ ⊕ κ') := by sorry
