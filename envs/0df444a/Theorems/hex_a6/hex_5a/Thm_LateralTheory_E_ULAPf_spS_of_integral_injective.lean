-- Prove2me | Theorems.hex_a6.hex_5a.Thm_LateralTheory_E_ULAPf_spS_of_integral_injective
-- name    : LateralTheory.E.ULAPf.spS_of_integral_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:57.122155+00:00
-- url     : https://prove2.me/theorems/a65ace3c-870b-552a-acc4-7941b3815aab
-- title:
--   ULAPf: sp S of integral injective
-- statement:
--   The ULAPf construction uses the sp S of integral injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpSOfIntegralInjective.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpSOfIntegralInjective.lean#L9-L17

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f2.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_SpSOfIntegralInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ULAPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.ULAPf.spS_of_integral_injective {C D : CommRingCat.{0}} (g : C ⟶ D) (hi : g.hom.IsIntegral)
    (hj : Function.Injective g.hom) : SpS g := by sorry
