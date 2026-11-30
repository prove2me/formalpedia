-- Prove2me | Theorems.hex_75.hex_58.Thm_LateralTheory_EtaleTrace_Cov_finrank_frac_of_stdSmooth
-- name    : LateralTheory.EtaleTrace.Cov.finrank_frac_of_stdSmooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:40.168564+00:00
-- url     : https://prove2.me/theorems/7558f8ad-1546-5945-84d6-1c3fdfc80300
-- title:
--   Cov: finrank frac of std Smooth
-- statement:
--   The Cov construction uses the finrank frac of std Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FieldDimPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FieldDimPf.lean#L8-L17

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_0b.hex_da.Def_Development_EtaleCohomology_EtaleTrace_FieldDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.finrank_frac_of_stdSmooth (k R K : Type) [Field k] [CommRing R] [IsDomain R] [Field K]
    [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K] [IsFractionRing R K] (d : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension d k R] :
    Module.finrank K Ω[K⁄k] = d := by sorry
