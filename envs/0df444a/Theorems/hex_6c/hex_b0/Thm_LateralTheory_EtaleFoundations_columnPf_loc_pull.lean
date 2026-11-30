-- Prove2me | Theorems.hex_6c.hex_b0.Thm_LateralTheory_EtaleFoundations_columnPf_loc_pull
-- name    : LateralTheory.EtaleFoundations.columnPf.loc_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:04.161168+00:00
-- url     : https://prove2.me/theorems/6cb0f021-a3f6-448d-9272-98fc10b26401
-- title:
--   column Pf: loc pull
-- statement:
--   The column Pf construction uses the loc pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L32-L35

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_fd.hex_f8.Def_Development_EtaleCohomology_TateTwists_columnPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.columnPf

theorem LateralTheory.EtaleFoundations.columnPf.loc_pull {U V : Scheme.{0}} {P : ∀ W : Scheme.{0}, (W ⟶ U) → Prop} (h : Loc U P) (g : V ⟶ U) :
    Loc V fun W k => P W (k ≫ g) := by sorry
