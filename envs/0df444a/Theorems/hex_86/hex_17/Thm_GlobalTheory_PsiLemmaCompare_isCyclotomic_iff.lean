-- Prove2me | Theorems.hex_86.hex_17.Thm_GlobalTheory_PsiLemmaCompare_isCyclotomic_iff
-- name    : GlobalTheory.PsiLemmaCompare.isCyclotomic_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:55.221095+00:00
-- url     : https://prove2.me/theorems/86179e1f-3c0b-4d3e-896e-062dce6c0642
-- title:
--   Psi Lemma Compare: is Cyclotomic iff
-- statement:
--   The Psi Lemma Compare construction uses the is Cyclotomic iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L247-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L247-L301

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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]

theorem GlobalTheory.PsiLemmaCompare.isCyclotomic_iff (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩) :
    OnePlusPowerCharacters.IsCyclotomic R ι ↔ FrobeniusBinomialReduction.IsCyclotomic R ι := by sorry
