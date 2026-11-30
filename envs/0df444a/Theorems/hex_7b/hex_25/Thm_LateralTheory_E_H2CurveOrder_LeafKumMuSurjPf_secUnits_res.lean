-- Prove2me | Theorems.hex_7b.hex_25.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_secUnits_res
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.secUnits_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:23.307565+00:00
-- url     : https://prove2.me/theorems/7b25476f-a167-5c21-8e5a-f244cf0638aa
-- title:
--   Leaf Kum Mu Surj Pf: sec Units res
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the sec Units res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L134-L137

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.secUnits_res {U V : Scheme.{0}} (f : V ⟶ U) (u : (Γ(U, ⊤))ˣ) :
    Sec.res f (ofRings.sec unitsF U ⟨Additive.ofMul u⟩ : Sec Gm U) =
      (ofRings.sec unitsF V ⟨Additive.ofMul (Units.map (Scheme.Γ.map f.op).hom.toMonoidHom u)⟩ : Sec Gm V) := by sorry
