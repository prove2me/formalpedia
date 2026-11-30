-- Prove2me | Theorems.hex_98.hex_1f.Thm_GlobalTheory_UnitLemma_CayleyCase_adjoin_stable
-- name    : GlobalTheory.UnitLemma.CayleyCase.adjoin_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:56:32.119944+00:00
-- url     : https://prove2.me/theorems/981f8c60-826e-4808-a28f-4989f72a0ecf
-- title:
--   Cayley Case: adjoin stable
-- statement:
--   The Cayley Case construction uses the adjoin stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaResiduallyUnipotentViaCayley.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaResiduallyUnipotentViaCayley.lean#L30-L37

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_95.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardStableLatticesStatement
import Definitions.hex_71.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjoinEqTopAndIsReducedOfCharpolySeparableStatement
import Definitions.hex_25.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMulLeftSeparableOfAdjoinEqTopStatement
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaResiduallyUnipotentViaCayley
import Theorems.hex_98.hex_23.Thm_GlobalTheory_UnitLemma_Orbit_adjoin_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.CayleyCase

theorem GlobalTheory.UnitLemma.CayleyCase.adjoin_stable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (a : A) (L : Submodule O A)
    (hL : ∀ y ∈ L, a * y ∈ L) : ∀ z ∈ Algebra.adjoin O ({a} : Set A), ∀ y ∈ L, z * y ∈ L := by sorry
