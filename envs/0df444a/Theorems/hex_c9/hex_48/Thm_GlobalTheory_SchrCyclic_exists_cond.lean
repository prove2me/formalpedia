-- Prove2me | Theorems.hex_c9.hex_48.Thm_GlobalTheory_SchrCyclic_exists_cond
-- name    : GlobalTheory.SchrCyclic.exists_cond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:37.286515+00:00
-- url     : https://prove2.me/theorems/c9486df7-b481-5892-be18-eba2446daee7
-- title:
--   Schr Cyclic: exists cond
-- statement:
--   The Schr Cyclic construction uses the exists cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L146-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpanTranslatesOfNonzeroSchwartz.lean#L146-L220

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_81.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrCyclic
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchrCyclic.exists_cond (ψ : AddChar (AF F) ℂ) (v : Pl F) (hc : Continuous (psiLoc ψ v))
    (hn : ∃ x : Fv F v, psiLoc ψ v x ≠ 1) :
    ∃ z : Fv F v, psiLoc ψ v z ≠ 1 ∧ ∀ s : Fv F v, Valued.v s < Valued.v z → psiLoc ψ v s = 1 := by sorry
