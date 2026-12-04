-- Prove2me | Theorems.hex_af.hex_fe.Thm_GlobalTheory_HomogCob_neB
-- name    : GlobalTheory.HomogCob.neB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:38.2621+00:00
-- url     : https://prove2.me/theorems/affe2e08-992d-526c-ae02-3bbe93ff95de
-- title:
--   Homog Cob: ne B
-- statement:
--   The Homog Cob construction uses the ne B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L212-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L212-L217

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

theorem GlobalTheory.HomogCob.neB {d : ℕ} (a β : Fin d →₀ ℕ) (j i : Fin d) (hji : j ≠ i) (h : β j = 0) :
    a + Finsupp.single j 1 ≠ β + Finsupp.single i 1 := by sorry
