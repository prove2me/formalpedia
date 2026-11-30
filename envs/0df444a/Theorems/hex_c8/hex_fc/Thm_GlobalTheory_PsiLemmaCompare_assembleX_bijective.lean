-- Prove2me | Theorems.hex_c8.hex_fc.Thm_GlobalTheory_PsiLemmaCompare_assembleX_bijective
-- name    : GlobalTheory.PsiLemmaCompare.assembleX_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:20.376113+00:00
-- url     : https://prove2.me/theorems/c8fc3a1c-923b-434b-a1c0-79c2b125e832
-- title:
--   Psi Lemma Compare: assemble X bijective
-- statement:
--   The Psi Lemma Compare construction uses the assemble X bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L130-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L130-L156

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
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]

theorem GlobalTheory.PsiLemmaCompare.assembleX_bijective : Function.Bijective (assembleX k l) := by sorry
