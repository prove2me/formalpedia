-- Prove2me | Theorems.hex_c3.hex_10.Thm_GlobalTheory_Models_SupModel_isHom_comp
-- name    : GlobalTheory.Models.SupModel.isHom_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:56.79645+00:00
-- url     : https://prove2.me/theorems/c3100970-51ac-4921-a605-3b3214883f0d
-- title:
--   Sup Model: is Hom comp
-- statement:
--   The Sup Model construction uses the is Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSup.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSup.lean#L11-L13

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.SupModel
variable {k G : Type} [Field k] [Group G]

theorem GlobalTheory.Models.SupModel.isHom_comp {A B C : Ob k G} {f : (Fin A.m → k) →ₗ[k] (Fin B.m → k)}
    {g : (Fin B.m → k) →ₗ[k] (Fin C.m → k)} (hf : IsHom A B f) (hg : IsHom B C g) : IsHom A C (g ∘ₗ f) := by sorry
