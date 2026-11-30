-- Prove2me | Theorems.hex_56.hex_f4.Thm_LateralTheory_EtaleFoundations_TensUnivPf_secMap_zsmul
-- name    : LateralTheory.EtaleFoundations.TensUnivPf.secMap_zsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:12.954729+00:00
-- url     : https://prove2.me/theorems/56f43f54-4ce5-473d-95f7-2ae0625a9536
-- title:
--   Tens Univ Pf: sec Map zsmul
-- statement:
--   The Tens Univ Pf construction uses the sec Map zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorUniversalPropertyOfDegreewise.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorUniversalPropertyOfDegreewise.lean#L111-L113

import Definitions.hex_8b.hex_83.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairUniversalProperty
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensUnivPf

theorem LateralTheory.EtaleFoundations.TensUnivPf.secMap_zsmul {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (n : ℤˣ) (a : Sec F U) :
    Sec.map φ (n • a) = n • Sec.map φ a := by sorry
