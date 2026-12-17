-- Prove2me | Theorems.hex_b4.hex_68.Thm_GlobalTheory_FormalAlg_ker_specMap_quotientMk
-- name    : GlobalTheory.FormalAlg.ker_specMap_quotientMk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:43:00.708808+00:00
-- url     : https://prove2.me/theorems/b4682d28-954b-5032-a0e0-e6f07067c6ee
-- title:
--   Formal Alg: ker spec Map quotient Mk
-- statement:
--   The Formal Alg construction uses the ker spec Map quotient Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeQuotientClosedImmersionIdealSheaf.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeQuotientClosedImmersionIdealSheaf.lean#L13-L44

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_88.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseIdealSheafOfIdealComapSpecMapSupportStatement
import Definitions.hex_1a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeQuotientClosedImmersionIdealSheaf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalAlg

theorem GlobalTheory.FormalAlg.ker_specMap_quotientMk (R : Type) [CommRing R] (J : Ideal R) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker =
      baseIdeal (𝟙 (Spec (CommRingCat.of R))) J := by sorry
