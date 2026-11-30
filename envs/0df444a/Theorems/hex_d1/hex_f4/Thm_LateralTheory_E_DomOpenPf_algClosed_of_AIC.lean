-- Prove2me | Theorems.hex_d1.hex_f4.Thm_LateralTheory_E_DomOpenPf_algClosed_of_AIC
-- name    : LateralTheory.E.DomOpenPf.algClosed_of_AIC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:39.816077+00:00
-- url     : https://prove2.me/theorems/d1f4a200-dc40-5c0a-a392-ca50cf5af055
-- title:
--   Dom Open Pf: alg Closed of AIC
-- statement:
--   The Dom Open Pf construction uses the alg Closed of AIC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L8-L35

import Definitions.hex_b2.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_EtAICPf
import Definitions.hex_02.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_DomOpenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.DomOpenPf

theorem LateralTheory.E.DomOpenPf.algClosed_of_AIC (T : Type) [CommRing T] [IsDomain T] (hT : AIC T) :
    IsAlgClosed (FractionRing T) := by sorry
