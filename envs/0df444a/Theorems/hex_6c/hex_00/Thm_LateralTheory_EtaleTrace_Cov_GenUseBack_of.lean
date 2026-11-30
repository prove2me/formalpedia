-- Prove2me | Theorems.hex_6c.hex_00.Thm_LateralTheory_EtaleTrace_Cov_GenUseBack_of
-- name    : LateralTheory.EtaleTrace.Cov.GenUseBack_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:59.03451+00:00
-- url     : https://prove2.me/theorems/6c00891f-a11c-5f73-8172-c1dcad4b8d4d
-- title:
--   Cov: Gen Use Back of
-- statement:
--   The Cov construction uses the Gen Use Back of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUseBackPf.lean#L53-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenUseBackPf.lean#L53-L81

import Definitions.hex_c8.hex_0d.Def_Development_EtaleCohomology_EtaleTrace_GenUsePf
import Definitions.hex_62.hex_2f.Def_Development_EtaleCohomology_EtaleTrace_GenUseBackPf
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

theorem LateralTheory.EtaleTrace.Cov.GenUseBack_of : GenUseBack := by sorry
