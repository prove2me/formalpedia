-- Prove2me | Theorems.hex_a5.hex_9d.Thm_LateralTheory_E_LIdemLiftPf_exists_monic_of_idem_mod
-- name    : LateralTheory.E.LIdemLiftPf.exists_monic_of_idem_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:26:12.401918+00:00
-- url     : https://prove2.me/theorems/a59dedbf-fb3f-5073-8844-05948545b919
-- title:
--   LIdem Lift Pf: exists monic of idem mod
-- statement:
--   The LIdem Lift Pf construction uses the exists monic of idem mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L72-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LIdemLiftPf.lean#L72-L112

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Definitions.hex_30.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_LIdemLiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LIdemLiftPf
open Polynomial

theorem LateralTheory.E.LIdemLiftPf.exists_monic_of_idem_mod {A : Type} [CommRing A] (I : Ideal A) (B : Type) [CommRing B] [Algebra A B]
    [Module.Finite A B] (b : B) (hb : b * b - b ∈ I.map (algebraMap A B)) :
    ∃ (g : A[X]) (d : ℕ), g.Monic ∧ aeval b g = 0 ∧
      g.map (Ideal.Quotient.mk I) = X ^ (d + 1) * (X - 1) ^ (d + 1) := by sorry
