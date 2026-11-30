-- Prove2me | Theorems.hex_d9.hex_75.Thm_LateralTheory_E_SecondDegreeKilling_Comp_rpl_comp
-- name    : LateralTheory.E.SecondDegreeKilling.Comp.rpl_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:14:04.739016+00:00
-- url     : https://prove2.me/theorems/d9753fda-28f6-5b00-81af-005e3e75100f
-- title:
--   Comp: rpl comp
-- statement:
--   The Comp construction uses the rpl comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/HkpullComp.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/HkpullComp.lean#L32-L38

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Comp
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut CochainComplex.HomComplex

theorem LateralTheory.E.SecondDegreeKilling.Comp.rpl_comp (q : ℕ) (i : ℤ) {U E U' E' U'' E'' : Scheme.{0}} (f : U ⟶ E) (f' : U' ⟶ E') (f'' : U'' ⟶ E'')
    (u : U' ⟶ U) (e : E' ⟶ E) (comm : f' ≫ e = u ≫ f) (u' : U'' ⟶ U') (e' : E'' ⟶ E') (comm' : f'' ≫ e' = u' ≫ f')
    (comm'' : f'' ≫ (e' ≫ e) = (u' ≫ u) ≫ f) (n : ℤ) (y : Hrel (ZMod q) (sch.map f) (tw q i) n) :
    rpl q i f' f'' u' e' comm' n (rpl q i f f' u e comm n y) = rpl q i f f'' (u' ≫ u) (e' ≫ e) comm'' n y := by sorry
