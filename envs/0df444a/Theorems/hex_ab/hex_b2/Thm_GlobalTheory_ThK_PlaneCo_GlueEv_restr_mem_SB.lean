-- Prove2me | Theorems.hex_ab.hex_b2.Thm_GlobalTheory_ThK_PlaneCo_GlueEv_restr_mem_SB
-- name    : GlobalTheory.ThK.PlaneCo.GlueEv.restr_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:18:36.612046+00:00
-- url     : https://prove2.me/theorems/abb27538-93d4-5850-b552-11d562920603
-- title:
--   Glue Ev: restr mem SB
-- statement:
--   The Glue Ev construction uses the restr mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityOfReciprocity.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityOfReciprocity.lean#L39-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuous
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityOfReciprocity
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.GlueEv
variable {R : Type} {κ κ' κ₁ : Type}

theorem GlobalTheory.ThK.PlaneCo.GlueEv.restr_mem_SB [CommRing R] [TopologicalSpace R] (eq : κ ≃ κ' ⊕ κ₁) (g : (κ → R) → ℂ)
    (hg : g ∈ SB (κ → R)) : restr eq g ∈ SB (κ₁ → R) := by sorry
