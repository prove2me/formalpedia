-- Prove2me | Theorems.hex_a1.hex_24.Thm_LateralTheory_EtaleFoundations_acycIffPf_exact_iff
-- name    : LateralTheory.EtaleFoundations.acycIffPf.exact_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:29:59.978766+00:00
-- url     : https://prove2.me/theorems/a1244205-9f70-5b25-aa03-a4bf5dbcfff3
-- title:
--   acyc Iff Pf: exact iff
-- statement:
--   The acyc Iff Pf construction uses the exact iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L31-L54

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

theorem LateralTheory.EtaleFoundations.acycIffPf.exact_iff (S : ShortComplex (Shv R)) : S.Exact ↔
    ∀ (U : Scheme.{0}) (z : Sec S.X₂ U), Sec.map S.g z = 0 →
      Loc U fun V g => ∃ y : Sec S.X₁ V, Sec.map S.f y = Sec.res g z := by sorry
