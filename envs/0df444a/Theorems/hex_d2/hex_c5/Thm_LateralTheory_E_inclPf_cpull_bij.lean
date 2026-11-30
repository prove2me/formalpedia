-- Prove2me | Theorems.hex_d2.hex_c5.Thm_LateralTheory_E_inclPf_cpull_bij
-- name    : LateralTheory.E.inclPf.cpull_bij
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:10.070246+00:00
-- url     : https://prove2.me/theorems/d2c56fbb-7f6c-5ffc-a1d5-8f8b9a499c52
-- title:
--   incl Pf: cpull bij
-- statement:
--   The incl Pf construction uses the cpull bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L107-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L107-L133

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_44.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_inclPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.inclPf
universe v u
variable {R : Type} [CommRing R] {A B I : Cx R} (φ : A ⟶ B)

theorem LateralTheory.E.inclPf.cpull_bij [I.IsStrictlyGE 0] (M : ℤ) (hiso : ∀ p, M ≤ p → IsIso (φ.f p))
    (hz : ∀ p, p < M → IsZero (A.X p)) (n : ℤ) (hn : n + 1 + M ≤ 0) :
    Function.Bijective (cpull φ I n) := by sorry
