-- Prove2me | Theorems.hex_50.hex_cd.Thm_GlobalTheory_ThK_AdaptEv_hasCompactSupport_comp_extend_by_zero
-- name    : GlobalTheory.ThK.AdaptEv.hasCompactSupport_comp_extend_by_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:16:59.993458+00:00
-- url     : https://prove2.me/theorems/50cdac54-e65f-5f24-b48c-09ba250553d8
-- title:
--   Adapt Ev: has Compact Support comp extend by zero
-- statement:
--   The Adapt Ev construction uses the has Compact Support comp extend by zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictionPreservesAdelicSchwartz.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictionPreservesAdelicSchwartz.lean#L41-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_f0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartz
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv

theorem GlobalTheory.ThK.AdaptEv.hasCompactSupport_comp_extend_by_zero {κ ι κ₁ R : Type} [Zero R] [TopologicalSpace R]
    (eq : κ ≃ ι ⊕ κ₁) {g : (κ → R) → ℂ} (hg : HasCompactSupport g) : HasCompactSupport (g ∘ ext0 eq) := by sorry
