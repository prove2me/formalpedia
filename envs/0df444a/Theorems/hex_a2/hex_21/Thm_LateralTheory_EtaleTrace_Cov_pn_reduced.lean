-- Prove2me | Theorems.hex_a2.hex_21.Thm_LateralTheory_EtaleTrace_Cov_pn_reduced
-- name    : LateralTheory.EtaleTrace.Cov.pn_reduced
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:18.5469+00:00
-- url     : https://prove2.me/theorems/a221fb92-9004-48f9-b51f-8ec1bea05ab4
-- title:
--   Cov: pn reduced
-- statement:
--   The Cov construction uses the pn reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNIntegralPf.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PNIntegralPf.lean#L19-L26

import Definitions.hex_01.hex_57.Def_Development_EtaleCohomology_EtaleTrace_PNBasicPf
import Definitions.hex_9c.hex_de.Def_Development_EtaleCohomology_EtaleTrace_PNIntegralPf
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

theorem LateralTheory.EtaleTrace.Cov.pn_reduced (k : Type) [Field k] (d : ℕ) : IsReduced (PN k d) := by sorry
