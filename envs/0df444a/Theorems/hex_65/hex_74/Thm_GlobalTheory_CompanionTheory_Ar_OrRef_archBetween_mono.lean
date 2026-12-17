-- Prove2me | Theorems.hex_65.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_archBetween_mono
-- name    : GlobalTheory.CompanionTheory.Ar.OrRef.archBetween_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:35:30.721647+00:00
-- url     : https://prove2.me/theorems/65743bcc-40a8-5663-aaa5-9bd38b1601c3
-- title:
--   Or Ref: arch Between mono
-- statement:
--   The Or Ref construction uses the arch Between mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HasReferenceOfSandwichAllPrimes.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HasReferenceOfSandwichAllPrimes.lean#L79-L83

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapCompStatement
import Definitions.hex_42.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootTowerUniformHeightBoundStatement
import Definitions.hex_57.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareThirdStatement
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_fa.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimes
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrRef

theorem GlobalTheory.CompanionTheory.Ar.OrRef.archBetween_mono {Ψ : Type} [Fintype Ψ] {N : ℕ} {M R : Top.RootModel Ψ N} {i : R.Ω →+* M.Ω}
    {u : Option (Ψ × Fin N) → M.Ω} {t : ℝ} {lam : Top.Wt Ψ N} {s lo hi lo' hi' : ℝ}
    (h : Ht.ArchBetween M R i u t lam s lo hi) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    Ht.ArchBetween M R i u t lam s lo' hi' := by sorry
