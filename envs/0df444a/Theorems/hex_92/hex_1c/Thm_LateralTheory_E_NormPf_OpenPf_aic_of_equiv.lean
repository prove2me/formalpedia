-- Prove2me | Theorems.hex_92.hex_1c.Thm_LateralTheory_E_NormPf_OpenPf_aic_of_equiv
-- name    : LateralTheory.E.NormPf.OpenPf.aic_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:57.758916+00:00
-- url     : https://prove2.me/theorems/921c8303-c709-57a9-8548-6e41c30f5000
-- title:
--   Open Pf: aic of equiv
-- statement:
--   The Open Pf construction uses the aic of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/OpenPf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/OpenPf.lean#L8-L17

import Definitions.hex_df.hex_bb.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization
import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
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
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.OpenPf

theorem LateralTheory.E.NormPf.OpenPf.aic_of_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (h : GlobalTheory.EtC.AIC R) : GlobalTheory.EtC.AIC S := by sorry
