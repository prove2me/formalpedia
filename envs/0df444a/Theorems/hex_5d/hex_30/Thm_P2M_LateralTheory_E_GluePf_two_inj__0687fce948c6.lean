-- Prove2me | Theorems.hex_5d.hex_30.Thm_P2M_LateralTheory_E_GluePf_two_inj__0687fce948c6
-- name    : P2M_LateralTheory_E_GluePf_two_inj__0687fce948c6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:52.249403+00:00
-- url     : https://prove2.me/theorems/5d3027d4-5042-53d1-a83b-696796f98071
-- title:
--   P2 M Lateral Theory E Glue Pf two inj  0687fce948c6: P2 M Lateral Theory E Glue Pf two inj  0687fce948c6
-- statement:
--   The P2 M Lateral Theory E Glue Pf two inj  0687fce948c6 construction uses the P2 M Lateral Theory E Glue Pf two inj  0687fce948c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L69-L77

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem P2M_LateralTheory_E_GluePf_two_inj__0687fce948c6 (hM : MV) (H : Hyp) (q : ℕ) (i : ℤ) {X : Scheme.{0}} (O1 O2 : X.Opens) (hd : ∀ p, p ∈ O1 → p ∉ O2)
    (hc : ∀ p, p ∈ O1 ∨ p ∈ O2) (n : ℤ)
    (x : Ht q (sch.obj X) n i) (h1 : pull _ (sch.map O1.ι) _ _ x = 0) (h2 : pull _ (sch.map O2.ι) _ _ x = 0) : x = 0 := by sorry

alias «LateralTheory».«E».«GluePf».«two_inj'» := P2M_LateralTheory_E_GluePf_two_inj__0687fce948c6
