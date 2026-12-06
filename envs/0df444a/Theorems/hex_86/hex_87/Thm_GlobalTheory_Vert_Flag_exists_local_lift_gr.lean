-- Prove2me | Theorems.hex_86.hex_87.Thm_GlobalTheory_Vert_Flag_exists_local_lift_gr
-- name    : GlobalTheory.Vert.Flag.exists_local_lift_gr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:52:47.132337+00:00
-- url     : https://prove2.me/theorems/8687b9a5-339b-556e-9377-f17a091142cd
-- title:
--   Flag: exists local lift gr
-- statement:
--   The Flag construction uses the exists local lift gr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSectionLiftsLocally.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSectionLiftsLocally.lean#L9-L15

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSectionLiftsLocally
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Flag

theorem GlobalTheory.Vert.Flag.exists_local_lift_gr : ∀ {X : Scheme.{0}} {M : X.Modules} {N : ℕ} (fl : Vert.Flag M N)
    (i : Fin N) (U : X.Opens) (e : Γ(fl.gr i, U)) (y : X), y ∈ U →
    ∃ (W : X.Opens) (hW : W ≤ U) (t : Γ(fl.F i.succ, W)),
      y ∈ W ∧ (fl.π i).app W t = Twist.resM _ hW e := by sorry
