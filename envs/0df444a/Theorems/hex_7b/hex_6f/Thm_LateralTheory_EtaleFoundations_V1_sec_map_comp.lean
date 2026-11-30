-- Prove2me | Theorems.hex_7b.hex_6f.Thm_LateralTheory_EtaleFoundations_V1_sec_map_comp
-- name    : LateralTheory.EtaleFoundations.V1.sec_map_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:19.711134+00:00
-- url     : https://prove2.me/theorems/7b6f28f2-629f-55f0-bdee-d391392ee3e1
-- title:
--   V1: sec map comp
-- statement:
--   The V1 construction uses the sec map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum.lean#L51-L52

import Definitions.hex_2a.hex_fd.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleKummerChernClassCochainOfDegreeValues
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_b7.hex_62.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTriangleExists
import Definitions.hex_50.hex_04.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsSeparatedAndGlue
import Definitions.hex_76.hex_8e.Def_Development_EtaleCohomology_TateTwists_ExistsNaturalEtaleKummerDegreeOneValueOfRootsKum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.V1

theorem LateralTheory.EtaleFoundations.V1.sec_map_comp {R : Type} [CommRing R] {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}}
    (s : Sec F U) : Sec.map ψ (Sec.map φ s) = Sec.map (φ ≫ ψ) s := by sorry
