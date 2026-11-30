-- Prove2me | Theorems.hex_d1.hex_dc.Thm_LateralTheory_EtaleTrace_Cov_GenIn_of
-- name    : LateralTheory.EtaleTrace.Cov.GenIn_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:31:05.043371+00:00
-- url     : https://prove2.me/theorems/d1dc53bc-42f8-53f4-9bef-792acfa2fc82
-- title:
--   Cov: Gen In of
-- statement:
--   The Cov construction uses the Gen In of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenInPf.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenInPf.lean#L67-L76

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
open GenInPf

theorem LateralTheory.EtaleTrace.Cov.GenIn_of (hE : GenAwayEval) (hG : GenOfAway) : GenIn := by sorry
