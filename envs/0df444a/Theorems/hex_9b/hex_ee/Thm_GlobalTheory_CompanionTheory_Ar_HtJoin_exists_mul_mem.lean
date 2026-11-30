-- Prove2me | Theorems.hex_9b.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_mul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.HtJoin.exists_mul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:36:44.612925+00:00
-- url     : https://prove2.me/theorems/9beee47a-99b9-537f-a401-576acef897ed
-- title:
--   Ht Join: exists mul mem
-- statement:
--   The Ht Join construction uses the exists mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L56-L60

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.HtJoin.exists_mul_mem {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω} (h : CoordTie ℤ ξ x) {c : κ}
    (hc : x c ≠ 0) (a : Ω) : ∃ t ∈ chRing ℤ x c, t ≠ 0 ∧ t * a ∈ chRing ℤ x c := by sorry
