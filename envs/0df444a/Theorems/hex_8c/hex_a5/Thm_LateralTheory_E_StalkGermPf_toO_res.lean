-- Prove2me | Theorems.hex_8c.hex_a5.Thm_LateralTheory_E_StalkGermPf_toO_res
-- name    : LateralTheory.E.StalkGermPf.toO_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:06.20939+00:00
-- url     : https://prove2.me/theorems/8ca5bec6-a598-5057-aeb6-bb37cbde549a
-- title:
--   Stalk Germ Pf: to O res
-- statement:
--   The Stalk Germ Pf construction uses the to O res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGermPf.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGermPf.lean#L25-L29

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.StalkGermPf
variable {Y X S : Scheme.{0}}

theorem LateralTheory.E.StalkGermPf.toO_res (p : X ⟶ S) (s : S) {V U : S.Opens} (h : V ≤ U) (hV : s ∈ V) :
    toO p s V hV ≫ resO p h = toO p s U (h hV) := by sorry
