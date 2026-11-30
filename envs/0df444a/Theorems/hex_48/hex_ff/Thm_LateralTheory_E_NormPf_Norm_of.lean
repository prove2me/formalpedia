-- Prove2me | Theorems.hex_48.hex_ff.Thm_LateralTheory_E_NormPf_Norm_of
-- name    : LateralTheory.E.NormPf.Norm_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:39.652197+00:00
-- url     : https://prove2.me/theorems/48ffc908-4456-503e-baa4-b260121eae38
-- title:
--   Norm Pf: Norm of
-- statement:
--   The Norm Pf construction uses the Norm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization.lean#L20-L41

import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf

theorem LateralTheory.E.NormPf.Norm_of (h0 : OpenNbhdIC) (h1 : FFAlg) (h2 : NormAIC) : LateralTheory.E.ChowCut.Norm := by sorry
