-- Prove2me | Theorems.hex_ad.hex_96.Thm_GlobalTheory_LoopC_PerpDisc_key
-- name    : GlobalTheory.LoopC.PerpDisc.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:49:26.538132+00:00
-- url     : https://prove2.me/theorems/ad966ea5-19e4-54c9-a18b-2679109fe12d
-- title:
--   Perp Disc: key
-- statement:
--   The Perp Disc construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L155-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PerpendicularRankIdealBound.lean#L155-L209

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanInfEq
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBound
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.PerpDisc
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LoopC.PerpDisc.key (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate) (ha : ∀ x, h x x = 0 → x = 0)
    (L P : Submodule (𝓞 K) V) (hL : Submodule.IsLattice K L) (hi : Formalism.HermitianLatticesTheory.IsIntegralLat h L)
    (hP : P ≤ L) (I₁ I₂ : Ideal (𝓞 K)) (h1 : I₁ • dualInH h L ≤ L)
    (h2 : I₂ • dualInH h (L ⊓ (Submodule.span K (P : Set V)).restrictScalars (𝓞 K)) ≤
      L ⊓ (Submodule.span K (P : Set V)).restrictScalars (𝓞 K)) :
    (I₂ * I₁).map (RingOfIntegers.mapRingEquiv (starRingAut : K ≃+* K)) •
      dualInH h (L ⊓ (⨅ p ∈ P, LinearMap.ker (h p) : Submodule K V).restrictScalars (𝓞 K)) ≤
      L ⊓ (⨅ p ∈ P, LinearMap.ker (h p) : Submodule K V).restrictScalars (𝓞 K) := by sorry
