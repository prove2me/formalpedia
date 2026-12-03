-- Prove2me | Theorems.hex_bc.hex_36.Thm_LateralTheory_EtaleTrace_Cov_FSAffine_pf
-- name    : LateralTheory.EtaleTrace.Cov.FSAffine_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:24.772921+00:00
-- url     : https://prove2.me/theorems/bc361e8e-922a-57d5-a160-2c9f8aca3110
-- title:
--   Cov: FSAffine pf
-- statement:
--   The Cov construction uses the FSAffine pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean#L59-L85

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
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

theorem LateralTheory.EtaleTrace.Cov.FSAffine_pf : FSAffine := by sorry
