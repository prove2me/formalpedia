-- Prove2me | Theorems.hex_90.hex_03.Thm_GlobalTheory_PsiShiftProof_mem_of_iota_mem
-- name    : GlobalTheory.PsiShiftProof.mem_of_iota_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:01:20.961684+00:00
-- url     : https://prove2.me/theorems/900344db-a40d-5170-a368-c6de36f78ed2
-- title:
--   Psi Shift Proof: mem of iota mem
-- statement:
--   The Psi Shift Proof construction uses the mem of iota mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullBasis.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPullBasis.lean#L27-L29

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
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
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι

theorem GlobalTheory.PsiShiftProof.mem_of_iota_mem {a s : ℤ} (hs : (l - 1) * (a - 1) < s) {x : k⸨X⸩} (hx : ι x ∈ Dp k s) : x ∈ Dp k a := by sorry
