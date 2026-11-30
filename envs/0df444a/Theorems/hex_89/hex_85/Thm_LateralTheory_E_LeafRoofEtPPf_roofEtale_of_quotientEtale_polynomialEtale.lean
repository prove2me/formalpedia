-- Prove2me | Theorems.hex_89.hex_85.Thm_LateralTheory_E_LeafRoofEtPPf_roofEtale_of_quotientEtale_polynomialEtale
-- name    : LateralTheory.E.LeafRoofEtPPf.roofEtale_of_quotientEtale_polynomialEtale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:17.767492+00:00
-- url     : https://prove2.me/theorems/8985f0b1-4df1-470a-9495-ce5e704444be
-- title:
--   Leaf Roof Et PPf: roof Etale of quotient Etale polynomial Etale
-- statement:
--   The Leaf Roof Et PPf construction uses the roof Etale of quotient Etale polynomial Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPPf.lean#L29-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPPf.lean#L29-L78

import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafRoofEtPPf

theorem LateralTheory.E.LeafRoofEtPPf.roofEtale_of_quotientEtale_polynomialEtale (h1 : LeafQuotEt) (h2 : LeafPolyEt) : LateralTheory.E.LeafRoofEtPf.LeafRoofEtP := by sorry
