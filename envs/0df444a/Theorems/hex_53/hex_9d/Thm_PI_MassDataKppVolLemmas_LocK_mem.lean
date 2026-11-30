-- Prove2me | Theorems.hex_53.hex_9d.Thm_PI_MassDataKppVolLemmas_LocK_mem
-- name    : PI.MassDataKppVolLemmas.LocK_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:09:26.920402+00:00
-- url     : https://prove2.me/theorems/539d2563-ab6c-572c-8ec5-17fcd435208c
-- title:
--   Mass Data Kpp Vol Lemmas: Loc K mem
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc K mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocKMem.lean#L14-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocKMem.lean#L14-L45

import Mathlib
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.LocK_mem {ι : Type} (K2 : Set I.Gf) (hone : (1 : I.Gf) ∈ K2)
    (hmul : ∀ x ∈ K2, ∀ y ∈ K2, x * y ∈ K2) (g : ℕ) (hKg : ∀ x ∈ I.Kg g, x ∈ K2)
    (T : Finset ι) (χ : ι → Af I.F) (hid : ∀ p, χ p * χ p = χ p)
    (hort : ∀ p q, p ≠ q → χ p * χ q = 0) (c : Af I.F) (hc : c ∈ Formalism.UG.intAd I.F)
    (hgc : (g : Af I.F) * c = 1 - ∑ p ∈ T, χ p) (x : I.Gf) (hx : x ∈ I.Kset)
    (hloc : ∀ p ∈ T, locG I (χ p) x ∈ K2) : x ∈ K2 := by sorry
