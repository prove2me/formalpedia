-- Prove2me | Theorems.hex_5e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_isCtrOf
-- name    : GlobalTheory.CompanionTheory.Ar.HtJoin.exists_isCtrOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:36:38.785512+00:00
-- url     : https://prove2.me/theorems/5e677a18-e192-57ab-a059-6eb862ee1681
-- title:
--   Ht Join: exists is Ctr Of
-- statement:
--   The Ht Join construction uses the exists is Ctr Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L27-L30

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

theorem GlobalTheory.CompanionTheory.Ar.HtJoin.exists_isCtrOf {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ Y} {f : Y ⟶ X} {i : Ω →+* Ω'}
    (hf : Dominates ξ' ξ f i) (hg : IsCptGen ξ') (q : Cpt ξ') : ∃ h : genPt ξ ⤳ f q.1, IsCtrOf i ⟨f q.1, h⟩ q := by sorry
