-- Prove2me | Theorems.hex_8d.hex_0d.Thm_GlobalTheory_CycRoots_assoc_sub
-- name    : GlobalTheory.CycRoots.assoc_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:53.187143+00:00
-- url     : https://prove2.me/theorems/8d0dfee0-665b-48a7-822f-a11c22d17d88
-- title:
--   Cyc Roots: assoc sub
-- statement:
--   The Cyc Roots construction uses the assoc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoprimeVal.lean#L125-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoprimeVal.lean#L125-L156

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots

theorem GlobalTheory.CycRoots.assoc_sub {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
    (hl : ¬ IsUnit (l : O)) (ζ : O) (hm : ζ - 1 ∈ maximalIdeal O) (s : ℕ) (w : O⟦X⟧)
    (hw : IsUnit w) (b b' : ZMod l) (hb : b ^ s ≠ b' ^ s) (φ φ' : O⟦X⟧ →ₐ[O] O)
    (hφ : φ X = ζ ^ b.val - 1) (hφ' : φ' X = ζ ^ b'.val - 1) :
    Associated (φ (X ^ s * w) - φ' (X ^ s * w)) ((ζ - 1) ^ s) := by sorry
