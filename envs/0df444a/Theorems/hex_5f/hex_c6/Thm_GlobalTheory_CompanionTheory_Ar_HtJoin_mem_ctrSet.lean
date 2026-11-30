-- Prove2me | Theorems.hex_5f.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_mem_ctrSet
-- name    : GlobalTheory.CompanionTheory.Ar.HtJoin.mem_ctrSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:31:34.959545+00:00
-- url     : https://prove2.me/theorems/5fc66ccf-3c9d-4ebb-911d-183655cbfe69
-- title:
--   Ht Join: mem ctr Set
-- statement:
--   The Ht Join construction uses the mem ctr Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L62-L67

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_b4.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_mem_ctrSet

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

theorem GlobalTheory.CompanionTheory.Ar.HtJoin.mem_ctrSet {Ω₀ : Type} [Field Ω₀] {ξ' : Spec (CommRingCat.of Ω) ⟶ Y} {κ : Type} {x : κ → Ω₀} (i : Ω₀ →+* Ω)
    {c : κ} {p : Cpt ξ'} (hc : InChart ξ' (fun j => i (x j)) c p) : p ∈ ctrSet ℤ x i ξ' := by sorry
