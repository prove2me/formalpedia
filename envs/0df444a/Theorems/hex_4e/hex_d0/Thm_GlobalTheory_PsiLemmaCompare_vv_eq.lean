-- Prove2me | Theorems.hex_4e.hex_d0.Thm_GlobalTheory_PsiLemmaCompare_vv_eq
-- name    : GlobalTheory.PsiLemmaCompare.vv_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:39.552804+00:00
-- url     : https://prove2.me/theorems/4ed0c733-da89-48b9-bfdd-23eb731954b9
-- title:
--   Psi Lemma Compare: vv eq
-- statement:
--   The Psi Lemma Compare construction uses the vv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L13-L13

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k]

theorem GlobalTheory.PsiLemmaCompare.vv_eq : vv k = ((PowerSeries.X : k⟦X⟧) : k⸨X⸩) := by sorry
