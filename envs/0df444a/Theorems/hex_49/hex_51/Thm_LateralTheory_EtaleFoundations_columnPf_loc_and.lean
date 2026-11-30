-- Prove2me | Theorems.hex_49.hex_51.Thm_LateralTheory_EtaleFoundations_columnPf_loc_and
-- name    : LateralTheory.EtaleFoundations.columnPf.loc_and
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:57.715692+00:00
-- url     : https://prove2.me/theorems/495102bc-5582-42dc-95ec-dd590f87dfb6
-- title:
--   column Pf: loc and
-- statement:
--   The column Pf construction uses the loc and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/columnPf.lean#L16-L20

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

theorem LateralTheory.EtaleFoundations.columnPf.loc_and {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h1 : Loc U P) (h2 : Loc U Q) :
    Loc U fun V g => P V g ∧ Q V g := by sorry
