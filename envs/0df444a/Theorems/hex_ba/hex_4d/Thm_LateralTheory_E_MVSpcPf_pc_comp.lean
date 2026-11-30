-- Prove2me | Theorems.hex_ba.hex_4d.Thm_LateralTheory_E_MVSpcPf_pc_comp
-- name    : LateralTheory.E.MVSpcPf.pc_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:13.552774+00:00
-- url     : https://prove2.me/theorems/ba4df462-9183-5f3d-b7f1-0b8afc49da20
-- title:
--   MVSpc Pf: pc comp
-- statement:
--   The MVSpc Pf construction uses the pc comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L17-L18

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVSpcPf
variable {R : Type} [CommRing R] {I : Cx R}

theorem LateralTheory.E.MVSpcPf.pc_comp {K L M : Cx R} (φ : K ⟶ L) (ψ : L ⟶ M) {m : ℤ} (z : Cochain M I m) : pc (φ ≫ ψ) z = pc φ (pc ψ z) := by sorry
