-- Prove2me | Theorems.hex_8c.hex_7f.Thm_GlobalTheory_PairingScheme_exists_unitOn
-- name    : GlobalTheory.PairingScheme.exists_unitOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:34.951234+00:00
-- url     : https://prove2.me/theorems/8c7f1ecf-fc6c-5568-a369-3862f382e567
-- title:
--   Pairing Scheme: exists unit On
-- statement:
--   The Pairing Scheme construction uses the exists unit On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CommutatorPairingsEqOfCubeLBPairingIso.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CommutatorPairingsEqOfCubeLBPairingIso.lean#L15-L18

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_db.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAVStatement
import Definitions.hex_c0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.PairingScheme

theorem GlobalTheory.PairingScheme.exists_unitOn {K : Type} [CommRing K] (c : Γ(Sp K, ⊤)ˣ) : ∃ z : Kˣ, unitOn z = c := by sorry
