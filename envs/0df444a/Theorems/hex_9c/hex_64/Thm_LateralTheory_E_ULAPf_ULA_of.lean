-- Prove2me | Theorems.hex_9c.hex_64.Thm_LateralTheory_E_ULAPf_ULA_of
-- name    : LateralTheory.E.ULAPf.ULA_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:56.785815+00:00
-- url     : https://prove2.me/theorems/9c64bb31-c583-50a2-b782-9198988a4cbb
-- title:
--   ULAPf: ULA of
-- statement:
--   The ULAPf construction uses the ULA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpSOfIntegralInjective.lean#L25-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpSOfIntegralInjective.lean#L25-L54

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

theorem LateralTheory.E.ULAPf.ULA_of (hS : Stalk) (hP : AlgResProps) (hE : AICExt) (hD : DomCover) (hL : LocIE) (hU : ULAStalk) : ULA := by sorry
