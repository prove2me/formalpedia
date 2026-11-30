-- Prove2me | Theorems.hex_5a.hex_a5.Thm_LateralTheory_EtaleTrace_Cov_loc_local
-- name    : LateralTheory.EtaleTrace.Cov.loc_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:26:09.016325+00:00
-- url     : https://prove2.me/theorems/5aa53da4-d1c9-5001-9ebf-4424d6d8e986
-- title:
--   Cov: loc local
-- statement:
--   The Cov construction uses the loc local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoverCut.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoverCut.lean#L101-L103

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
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

theorem LateralTheory.EtaleTrace.Cov.loc_local (X : Scheme.{0}) [IsIntegral X] (x : X) : IsLocalRing (loc X x) := by sorry
