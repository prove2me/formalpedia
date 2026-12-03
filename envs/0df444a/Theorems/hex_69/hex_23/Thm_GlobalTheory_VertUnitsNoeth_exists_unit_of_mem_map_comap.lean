-- Prove2me | Theorems.hex_69.hex_23.Thm_GlobalTheory_VertUnitsNoeth_exists_unit_of_mem_map_comap
-- name    : GlobalTheory.VertUnitsNoeth.exists_unit_of_mem_map_comap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T04:43:31.507736+00:00
-- url     : https://prove2.me/theorems/6923ab2c-5b4b-5eea-bde9-d66c3b8e9c33
-- title:
--   Vert Units Noeth: exists unit of mem map comap
-- statement:
--   The Vert Units Noeth construction uses the exists unit of mem map comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivConstOriginNoeth.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivConstOriginNoeth.lean#L11-L33

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_c7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsFlatNormalStageAtOriginStatement
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDescentFlatNormalDomainsStatement
import Definitions.hex_88.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOriginNoeth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth

theorem GlobalTheory.VertUnitsNoeth.exists_unit_of_mem_map_comap {A' B' : Type} [CommRing A'] [CommRing B'] [IsDomain B']
    [IsLocalRing B'] (f : A' →+* B') (b : B')
    (h : b ∈ ((Ideal.span {b}).comap f).map f) : ∃ (d : A') (w : B'ˣ), b = f d * w := by sorry
