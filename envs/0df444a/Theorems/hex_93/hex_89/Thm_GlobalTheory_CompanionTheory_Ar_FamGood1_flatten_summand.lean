-- Prove2me | Theorems.hex_93.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_flatten_summand
-- name    : GlobalTheory.CompanionTheory.Ar.FamGood1.flatten_summand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:29:56.963158+00:00
-- url     : https://prove2.me/theorems/93896fd4-b203-5dea-9a32-25f1d0bc1da1
-- title:
--   Fam Good1: flatten summand
-- statement:
--   The Fam Good1 construction uses the flatten summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFamilyModelFacts.lean#L190-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFamilyModelFacts.lean#L190-L225

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC

theorem GlobalTheory.CompanionTheory.Ar.FamGood1.flatten_summand (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω]
    [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (x : (Σ k, ι k) → Ω) (d : ℕ)
    (hm : GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d)
    (hf : fnField O x = ⊤) (I : Type) [Fintype I] (E : Type) [AddCommGroup E] [Module Ω E]
    (U : I → Submodule Ω E) (Γ : I → (∀ k, ι k) → AddSubgroup E)
    (hΓ : ∀ j, IsLatFamily O x (Γ j) ∧ ∀ c, mseg x c ≠ 0 → ∃ S : Finset E,
      Γ j c = spanOver (chartRing O (mseg x) c) (S : Set E) ∧ Submodule.span Ω (S : Set E) = ⊤) :
    ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (ι' : K' → Type) (_ : ∀ k, Fintype (ι' k))
      (z : (Σ k, ι' k) → Ω),
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O (joinCoord x z)) d ∧
      ∀ j c, mseg (joinCoord x z) c ≠ 0 →
        LocFree (chartRing O (mseg (joinCoord x z)) c) (Module.finrank Ω E)
          (spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ j (restrictChart c) : Set E)) ∧
        Summand (spanOver (chartRing O (mseg (joinCoord x z)) c) (Γ j (restrictChart c) : Set E)) (U j) := by sorry
