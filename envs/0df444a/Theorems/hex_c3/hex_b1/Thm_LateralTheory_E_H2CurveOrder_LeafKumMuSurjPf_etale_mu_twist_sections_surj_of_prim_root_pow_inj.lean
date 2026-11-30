-- Prove2me | Theorems.hex_c3.hex_b1.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_etale_mu_twist_sections_surj_of_prim_root_pow_inj
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.etale_mu_twist_sections_surj_of_prim_root_pow_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:23.587631+00:00
-- url     : https://prove2.me/theorems/c3b1c215-8bab-541a-a049-3006df37a2fd
-- title:
--   Leaf Kum Mu Surj Pf: etale mu twist sections surj of prim root pow inj
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the etale mu twist sections surj of prim root pow inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L184-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L184-L185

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

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.etale_mu_twist_sections_surj_of_prim_root_pow_inj (hP : LeafKumMuSurjPrim) (hW : LeafKumMuSurjPow) (hI : LeafKumMuSurjInj) : LeafKumMuSurj := by sorry
