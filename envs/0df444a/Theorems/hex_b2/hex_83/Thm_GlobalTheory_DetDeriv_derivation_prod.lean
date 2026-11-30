-- Prove2me | Theorems.hex_b2.hex_83.Thm_GlobalTheory_DetDeriv_derivation_prod
-- name    : GlobalTheory.DetDeriv.derivation_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:46.199971+00:00
-- url     : https://prove2.me/theorems/b283d135-af00-5106-9397-b35d3912e6c0
-- title:
--   Det Deriv: derivation prod
-- statement:
--   The Det Deriv construction uses the derivation prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDetEqDoubleSumAdjugateEntry.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDetEqDoubleSumAdjugateEntry.lean#L7-L20

import Mathlib
import Definitions.hex_f7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open GlobalTheory GlobalTheory.DetDeriv

theorem GlobalTheory.DetDeriv.derivation_prod {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
    {ι : Type} [DecidableEq ι] (δ : Derivation K R R) (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * δ (f i) := by sorry
