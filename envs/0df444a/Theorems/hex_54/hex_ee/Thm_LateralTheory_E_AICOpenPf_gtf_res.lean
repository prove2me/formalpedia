-- Prove2me | Theorems.hex_54.hex_ee.Thm_LateralTheory_E_AICOpenPf_gtf_res
-- name    : LateralTheory.E.AICOpenPf.gtf_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:45.90857+00:00
-- url     : https://prove2.me/theorems/54ee5ff7-add4-4a25-8c17-5d947bab237e
-- title:
--   AICOpen Pf: gtf res
-- statement:
--   The AICOpen Pf construction uses the gtf res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICOpenPf.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AICOpenPf.lean#L30-L33

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_bd.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_AICOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICOpenPf
open LateralTheory.E.t_E2Cut LateralTheory.E.SteinPf

theorem LateralTheory.E.AICOpenPf.gtf_res {Z : Scheme.{0}} [IsIntegral Z] {U W : Z.Opens} (i : U ⟶ W) [Nonempty U] [Nonempty W] (s : Γ(Z, W)) :
    Z.germToFunctionField U (Z.presheaf.map i.op s) = Z.germToFunctionField W s := by sorry
