-- Prove2me | Theorems.hex_ba.hex_0e.Thm_GlobalTheory_HomogCob_hom_addLaw
-- name    : GlobalTheory.HomogCob.hom_addLaw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:05:08.851264+00:00
-- url     : https://prove2.me/theorems/ba0e23a8-6cff-5932-be29-c8d7a0faa425
-- title:
--   Homog Cob: hom add Law
-- statement:
--   The Homog Cob construction uses the hom add Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L84-L86

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.HomogCob.hom_addLaw (d : ℕ) (i : Fin d) :
    ∀ e : Fin d ⊕ Fin d →₀ ℕ, e.degree ≠ 1 → coeff e (addLaw R d i) = 0 := by sorry
