-- Prove2me | Theorems.hex_68.hex_f0.Thm_GlobalTheory_FlatModel_locallyOfFiniteType_spMap_inclusion
-- name    : GlobalTheory.FlatModel.locallyOfFiniteType_spMap_inclusion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:46.309877+00:00
-- url     : https://prove2.me/theorems/68f0d943-1a8a-5a74-bdef-c2b52bd47a65
-- title:
--   Flat Model: locally Of Finite Type sp Map inclusion
-- statement:
--   The Flat Model construction uses the locally Of Finite Type sp Map inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelChangeLocallyFiniteType.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelChangeLocallyFiniteType.lean#L14-L22

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_17.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.locallyOfFiniteType_spMap_inclusion {F F' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F']
    (hle : F ≤ F') : LocallyOfFiniteType (spMap (IntermediateField.inclusion hle).toRingHom) := by sorry
