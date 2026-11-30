-- Prove2me | Theorems.hex_a5.hex_0c.Thm_LateralTheory_E_DomOpenPf_isEpi
-- name    : LateralTheory.E.DomOpenPf.isEpi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:57:39.677593+00:00
-- url     : https://prove2.me/theorems/a50ca6b1-4f22-5c74-bfb3-e929b3013871
-- title:
--   Dom Open Pf: is Epi
-- statement:
--   The Dom Open Pf construction uses the is Epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L90-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomOpenPf.lean#L90-L105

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

theorem LateralTheory.E.DomOpenPf.isEpi (T D : Type) [CommRing T] [IsDomain T] [CommRing D] [IsDomain D] [Algebra T D]
    [Algebra.Etale T D] (hT : AIC T) : Algebra.IsEpi T D := by sorry
