-- Prove2me | Theorems.hex_4a.hex_63.Thm_GlobalTheory_PDiv_pow_sub_counit_mem_frobKerIdeal
-- name    : GlobalTheory.PDiv.pow_sub_counit_mem_frobKerIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:55:08.446684+00:00
-- url     : https://prove2.me/theorems/4a6332ae-6c52-5406-b4ca-bb4d0a22e0b9
-- title:
--   PDiv: pow sub counit mem frob Ker Ideal
-- statement:
--   The PDiv construction uses the pow sub counit mem frob Ker Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeFrobeniusKernelIdealLeFrobeniusKernelIde.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeFrobeniusKernelIdealLeFrobeniusKernelIde.lean#L14-L22

import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIde
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra Bialgebra
open GlobalTheory GlobalTheory.PDiv
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDiv.pow_sub_counit_mem_frobKerIdeal {p : ℕ} [Fact p.Prime] {R H : Type} [CommRing R]
    [CommRing H] [Bialgebra R H] (h : (p : R) = 0) (a : H) :
    a ^ p - algebraMap R H (counit (R := R) (a ^ p)) ∈ frobKerIdeal p R H := by sorry
