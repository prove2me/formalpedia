-- Prove2me | Theorems.hex_74.hex_c4.Thm_LateralTheory_E_NormACPf_aic_of_subsingleton
-- name    : LateralTheory.E.NormACPf.aic_of_subsingleton
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:02:16.986007+00:00
-- url     : https://prove2.me/theorems/74c4d79a-ecb5-49af-9b09-e4dbef7e1e5e
-- title:
--   Norm ACPf: aic of subsingleton
-- statement:
--   The Norm ACPf construction uses the aic of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NormACPf.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NormACPf.lean#L21-L22

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_a3.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_NormACPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.NormACPf

theorem LateralTheory.E.NormACPf.aic_of_subsingleton (R : Type) [CommRing R] [Subsingleton R] : AIC R := by sorry
