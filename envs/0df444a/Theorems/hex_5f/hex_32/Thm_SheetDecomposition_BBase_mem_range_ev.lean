-- Prove2me | Theorems.hex_5f.hex_32.Thm_SheetDecomposition_BBase_mem_range_ev
-- name    : SheetDecomposition.BBase.mem_range_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:06:56.141421+00:00
-- url     : https://prove2.me/theorems/5f32461c-7294-495c-b066-d42c181cbe74
-- title:
--   BBase: mem range ev
-- statement:
--   The BBase construction uses the mem range ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L67-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PrimeIdealOfFromSpec.lean#L67-L89

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem SheetDecomposition.BBase.mem_range_ev {U : X.Opens} (hU : IsAffineOpen U) (hg : genPt ξ ∈ U) (hs : ∀ q ∈ U, genPt ξ ⤳ q)
    {a : Ω} (ha : ∀ q (hq : q ∈ U), a ∈ regAt ξ ⟨q, hs q hq⟩) : a ∈ (ev ξ U hg).range := by sorry
