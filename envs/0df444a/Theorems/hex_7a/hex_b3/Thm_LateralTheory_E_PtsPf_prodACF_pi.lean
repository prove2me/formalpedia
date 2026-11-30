-- Prove2me | Theorems.hex_7a.hex_b3.Thm_LateralTheory_E_PtsPf_prodACF_pi
-- name    : LateralTheory.E.PtsPf.prodACF_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:28.137268+00:00
-- url     : https://prove2.me/theorems/7ab36233-4484-5fbd-a6eb-de0f1794b469
-- title:
--   Pts Pf: prod ACF pi
-- statement:
--   The Pts Pf construction uses the prod ACF pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdACFField.lean#L19-L38

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_38.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProdACFField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut
open LateralTheory LateralTheory.E LateralTheory.E.PtsPf
attribute [local instance] PrimeSpectrum.isPrime

theorem LateralTheory.E.PtsPf.prodACF_pi {ι : Type} (W : ι → Type) [∀ i, CommRing (W i)] (h : ∀ i, ProdACF (W i)) :
    ProdACF (∀ i, W i) := by sorry
