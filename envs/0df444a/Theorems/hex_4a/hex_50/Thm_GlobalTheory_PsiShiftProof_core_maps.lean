-- Prove2me | Theorems.hex_4a.hex_50.Thm_GlobalTheory_PsiShiftProof_core_maps
-- name    : GlobalTheory.PsiShiftProof.core_maps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:35.471815+00:00
-- url     : https://prove2.me/theorems/4a50e9cc-53c9-4ed3-b40e-594db08915f2
-- title:
--   Psi Shift Proof: core maps
-- statement:
--   The Psi Shift Proof construction uses the core maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfAssembleMem.lean#L496-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfAssembleMem.lean#L496-L505

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l] {n : ℕ}
variable (h5 : 5 ≤ l) (H : Matrix (Fin n) (Fin n) k⸨X⸩) (hH : ∀ i m, (H - 1) i m ∈ Dp k 2)
include h5 hH

theorem GlobalTheory.PsiShiftProof.core_maps {s : ℤ} (x : Fin n → k⸨X⸩) (hx : ∀ i, psiPi k l (x i) = 0) (hs : ∀ i, x i ∈ Dp k (l * s))
    (i : Fin n) : psiPi k l (∑ m, phiPi k l (H i m) * gamPi k l (x m) - x i) = 0 ∧
      ∑ m, phiPi k l (H i m) * gamPi k l (x m) - x i ∈ Dp k (l * (s + 1)) := by sorry
