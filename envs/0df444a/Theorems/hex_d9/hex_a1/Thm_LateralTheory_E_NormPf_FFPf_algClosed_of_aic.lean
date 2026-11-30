-- Prove2me | Theorems.hex_d9.hex_a1.Thm_LateralTheory_E_NormPf_FFPf_algClosed_of_aic
-- name    : LateralTheory.E.NormPf.FFPf.algClosed_of_aic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:06.87912+00:00
-- url     : https://prove2.me/theorems/d9a17677-baee-49f5-927c-672cf1cdec8e
-- title:
--   FFPf: alg Closed of aic
-- statement:
--   The FFPf construction uses the alg Closed of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AlgClosedOfAic.lean#L8-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AlgClosedOfAic.lean#L8-L46

import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.FFPf

theorem LateralTheory.E.NormPf.FFPf.algClosed_of_aic (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h : GlobalTheory.EtC.AIC R) : IsAlgClosed K := by sorry
