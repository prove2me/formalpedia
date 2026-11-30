-- Prove2me | Theorems.hex_a0.hex_0e.Thm_LateralTheory_EtaleFoundations_acycIffPf_iCycles_surj
-- name    : LateralTheory.EtaleFoundations.acycIffPf.iCycles_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:00.148615+00:00
-- url     : https://prove2.me/theorems/a00e0af0-afa5-59c7-8c16-81e34de1a20a
-- title:
--   acyc Iff Pf: i Cycles surj
-- statement:
--   The acyc Iff Pf construction uses the i Cycles surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L24-L29

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.acycIffPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.acycIffPf.iCycles_surj (S : ShortComplex (Shv R)) (U : Scheme.{0}) (z : Sec S.X₂ U) (hz : Sec.map S.g z = 0) :
    ∃ c : Sec S.cycles U, Sec.map S.iCycles c = z := by sorry
