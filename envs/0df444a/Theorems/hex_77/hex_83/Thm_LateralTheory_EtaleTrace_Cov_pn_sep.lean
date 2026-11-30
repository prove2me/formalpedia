-- Prove2me | Theorems.hex_77.hex_83.Thm_LateralTheory_EtaleTrace_Cov_pn_sep
-- name    : LateralTheory.EtaleTrace.Cov.pn_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:31:35.552555+00:00
-- url     : https://prove2.me/theorems/77832833-98d2-54ac-ba20-cb20ddaa902b
-- title:
--   Cov: pn sep
-- statement:
--   The Cov construction uses the pn sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNBasicPf.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNBasicPf.lean#L9-L10

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_01.hex_57.Def_Development_EtaleCohomology_EtaleTrace_PNBasicPf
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

theorem LateralTheory.EtaleTrace.Cov.pn_sep (k : Type) [Field k] (d : ℕ) : IsSeparated (PNto k d) := by sorry
