-- Prove2me | Theorems.hex_b5.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_chRing_le
-- name    : GlobalTheory.CompanionTheory.Ar.HtJoin.chRing_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:29.215808+00:00
-- url     : https://prove2.me/theorems/b50d7036-3807-4b74-944b-600fab6377b7
-- title:
--   Ht Join: ch Ring le
-- statement:
--   The Ht Join construction uses the ch Ring le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L121-L132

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
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω] {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}

theorem GlobalTheory.CompanionTheory.Ar.HtJoin.chRing_le (hs : ∀ c, s c = u₁ (π₁ c) * u₂ (π₂ c) * u₃ (π₃ c)) {c : κ} (h : s c ≠ 0) (R : Subring Ω)
    (h1 : ∀ j, u₁ j / u₁ (π₁ c) ∈ R) (h2 : ∀ j, u₂ j / u₂ (π₂ c) ∈ R) (h3 : ∀ j, u₃ j / u₃ (π₃ c) ∈ R) :
    ∀ a ∈ chRing ℤ s c, a ∈ R := by sorry
