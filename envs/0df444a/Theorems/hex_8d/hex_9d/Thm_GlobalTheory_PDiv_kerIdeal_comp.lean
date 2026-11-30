-- Prove2me | Theorems.hex_8d.hex_9d.Thm_GlobalTheory_PDiv_kerIdeal_comp
-- name    : GlobalTheory.PDiv.kerIdeal_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T23:36:58.050823+00:00
-- url     : https://prove2.me/theorems/8d9d990b-a087-422d-b333-bca5ba34700d
-- title:
--   PDiv: ker Ideal comp
-- statement:
--   The PDiv construction uses the ker Ideal comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KerIdealCompOfSurjective.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KerIdealCompOfSurjective.lean#L155-L157

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerIdealCompOfSurjective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.PDiv
variable {R A B C D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [Bialgebra R A] [Bialgebra R B] [Bialgebra R C] [Bialgebra R D]

theorem GlobalTheory.PDiv.kerIdeal_comp (g : A →ₐc[R] B) (f : C →ₐc[R] A) :
    kerIdeal (g.comp f) = Ideal.map (g : A →ₐ[R] B) (kerIdeal f) := by sorry
