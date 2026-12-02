-- Prove2me | Theorems.hex_72.hex_a5.Thm_LateralTheory_E_DomCoverPf_DomCover_of
-- name    : LateralTheory.E.DomCoverPf.DomCover_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:48.452472+00:00
-- url     : https://prove2.me/theorems/72a57c08-9b95-586d-aba0-544b6add2731
-- title:
--   Dom Cover Pf: Dom Cover of
-- statement:
--   The Dom Cover Pf construction uses the Dom Cover of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomCoverPf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomCoverPf.lean#L19-L23

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_02.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonDenom
import Definitions.hex_79.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailTer
import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.DomCoverPf

theorem LateralTheory.E.DomCoverPf.DomCover_of (h2 : IdemCover) : t_E3Cut.DomCover := by sorry
