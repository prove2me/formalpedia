-- Prove2me | Theorems.hex_83.hex_80.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_loc_and
-- name    : LateralTheory.EtaleFoundations.FirstChernUniqueness.loc_and
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:09.932416+00:00
-- url     : https://prove2.me/theorems/8380efe2-3045-5b00-894e-f09c883491a6
-- title:
--   First Chern Uniqueness: loc and
-- statement:
--   The First Chern Uniqueness construction uses the loc and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L55-L59

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FirstChernUniqueness

theorem LateralTheory.EtaleFoundations.FirstChernUniqueness.loc_and {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (hP : Loc U P) (hQ : Loc U Q) :
    Loc U fun V g => P V g ∧ Q V g := by sorry
