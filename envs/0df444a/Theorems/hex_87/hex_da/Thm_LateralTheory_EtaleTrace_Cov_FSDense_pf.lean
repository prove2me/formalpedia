-- Prove2me | Theorems.hex_87.hex_da.Thm_LateralTheory_EtaleTrace_Cov_FSDense_pf
-- name    : LateralTheory.EtaleTrace.Cov.FSDense_pf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:58.712016+00:00
-- url     : https://prove2.me/theorems/87da7c40-15ba-5233-a4ea-f6f9e308f562
-- title:
--   Cov: FSDense pf
-- statement:
--   The Cov construction uses the FSDense pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfDense.lean#L13-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfDense.lean#L13-L49

import Definitions.hex_3c.hex_fe.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPf
import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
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

theorem LateralTheory.EtaleTrace.Cov.FSDense_pf : FSDense := by sorry
