-- Prove2me | Theorems.hex_5c.hex_1d.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_sum_Icc_telescope
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.sum_Icc_telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:15.749356+00:00
-- url     : https://prove2.me/theorems/5c1da6c5-1417-5896-8ea3-661a28dbc1bc
-- title:
--   Unramified Whittaker GL2: sum Icc telescope
-- statement:
--   The Unramified Whittaker GL2 construction uses the sum Icc telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SumIccTelescope.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/SumIccTelescope.lean#L9-L19

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_35.hex_b9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SumIccTelescope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical AddMonoidAlgebra Matrix
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.sum_Icc_telescope (f : ℤ → ℂ) (lo hi : ℤ) (h : lo ≤ hi + 1) :
    ∑ k ∈ Finset.Icc lo hi, (f k - f (k + 1)) = f lo - f (hi + 1) := by sorry
