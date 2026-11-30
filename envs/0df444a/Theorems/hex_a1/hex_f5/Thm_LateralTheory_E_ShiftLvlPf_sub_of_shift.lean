-- Prove2me | Theorems.hex_a1.hex_f5.Thm_LateralTheory_E_ShiftLvlPf_sub_of_shift
-- name    : LateralTheory.E.ShiftLvlPf.sub_of_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:06.614059+00:00
-- url     : https://prove2.me/theorems/a1f568e4-1388-51df-b96d-3f177ff2477f
-- title:
--   Shift Lvl Pf: sub of shift
-- statement:
--   The Shift Lvl Pf construction uses the sub of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L34-L44

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_7c.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_ShiftLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.ShiftLvlPf
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem LateralTheory.E.ShiftLvlPf.sub_of_shift {A0 Ap : CochainComplex C ℤ} (I : CochainComplex C ℤ) (p n : ℤ) (e : Ap ≅ A0⟦p⟧)
    (h : Subsingleton (CohomologyClass A0 I (n - p))) : Subsingleton (CohomologyClass Ap I n) := by sorry
