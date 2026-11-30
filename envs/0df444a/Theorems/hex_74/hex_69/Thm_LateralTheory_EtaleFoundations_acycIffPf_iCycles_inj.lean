-- Prove2me | Theorems.hex_74.hex_69.Thm_LateralTheory_EtaleFoundations_acycIffPf_iCycles_inj
-- name    : LateralTheory.EtaleFoundations.acycIffPf.iCycles_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:04.696225+00:00
-- url     : https://prove2.me/theorems/7469e284-fa64-503c-a34f-a7e0aa058dac
-- title:
--   acyc Iff Pf: i Cycles inj
-- statement:
--   The acyc Iff Pf construction uses the i Cycles inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L19-L22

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

theorem LateralTheory.EtaleFoundations.acycIffPf.iCycles_inj (S : ShortComplex (Shv R)) (U : Scheme.{0}) :
    Function.Injective (Sec.map S.iCycles (U := U)) := by sorry
