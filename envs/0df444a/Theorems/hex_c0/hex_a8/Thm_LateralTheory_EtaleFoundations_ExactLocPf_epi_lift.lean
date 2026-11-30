-- Prove2me | Theorems.hex_c0.hex_a8.Thm_LateralTheory_EtaleFoundations_ExactLocPf_epi_lift
-- name    : LateralTheory.EtaleFoundations.ExactLocPf.epi_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:34.108571+00:00
-- url     : https://prove2.me/theorems/c0a8fdae-b296-546c-8ae7-65ccd1b60bd1
-- title:
--   Exact Loc Pf: epi lift
-- statement:
--   The Exact Loc Pf construction uses the epi lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExactLocPf.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExactLocPf.lean#L19-L21

import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Definitions.hex_bd.hex_68.Def_Development_EtaleCohomology_TateTwists_ExactLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ExactLocPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.ExactLocPf.epi_lift (S : ShortComplex (Shv R)) (hS : S.Exact) :
    Epi (kernel.lift S.g S.f S.zero) := by sorry
