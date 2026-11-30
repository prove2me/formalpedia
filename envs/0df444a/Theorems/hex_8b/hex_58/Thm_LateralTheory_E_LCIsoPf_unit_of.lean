-- Prove2me | Theorems.hex_8b.hex_58.Thm_LateralTheory_E_LCIsoPf_unit_of
-- name    : LateralTheory.E.LCIsoPf.unit_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:58:58.261653+00:00
-- url     : https://prove2.me/theorems/8b58e646-4c86-563f-aff1-bae5dae18273
-- title:
--   LCIso Pf: unit of
-- statement:
--   The LCIso Pf construction uses the unit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCIsoPf.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCIsoPf.lean#L23-L24

import Definitions.hex_71.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_ChartSurjCut
import Definitions.hex_a0.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LCIsoPf
import Theorems.hex_19.hex_bf.Thm_LateralTheory_E_t_E2Cut_unit_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ChartSurjCut
open LateralTheory LateralTheory.E LateralTheory.E.LCIsoPf

theorem LateralTheory.E.LCIsoPf.unit_of {q : ℕ} {S X : Scheme.{0}} (ζ : Prim q Γ(S, ⊤)) (s : X ⟶ S) : IsUnit (q : Γ(X, ⊤)) := by sorry
