-- Prove2me | Theorems.hex_5c.hex_e8.Thm_HumanVerification_CauchyCrofton_isClosed_radSet
-- name    : HumanVerification.CauchyCrofton.isClosed_radSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:35.485689+00:00
-- url     : https://prove2.me/theorems/5ce87cf5-f548-5c4d-ad9f-df7e856c17d6
-- title:
--   Cauchy Crofton: is Closed rad Set
-- statement:
--   The Cauchy Crofton construction uses the is Closed rad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L227-L231
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L227-L231

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.isClosed_radSet (θ : ℝ) : IsClosed (radSet K θ) := by sorry
