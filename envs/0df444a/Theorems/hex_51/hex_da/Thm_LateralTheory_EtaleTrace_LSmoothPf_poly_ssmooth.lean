-- Prove2me | Theorems.hex_51.hex_da.Thm_LateralTheory_EtaleTrace_LSmoothPf_poly_ssmooth
-- name    : LateralTheory.EtaleTrace.LSmoothPf.poly_ssmooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:08.302937+00:00
-- url     : https://prove2.me/theorems/51dabb27-1577-5784-af9f-e5d8df9a0ea2
-- title:
--   LSmooth Pf: poly ssmooth
-- statement:
--   The LSmooth Pf construction uses the poly ssmooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LSmoothPf.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LSmoothPf.lean#L24-L26

import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_26.hex_c5.Def_Development_EtaleCohomology_EtaleTrace_LSmoothPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LSmoothPf

theorem LateralTheory.EtaleTrace.LSmoothPf.poly_ssmooth (k : Type) [CommRing k] (N : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension N k (MvPolynomial (Fin N) k) := by sorry
