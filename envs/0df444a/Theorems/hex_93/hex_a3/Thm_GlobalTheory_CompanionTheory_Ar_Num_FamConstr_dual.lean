-- Prove2me | Theorems.hex_93.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_dual
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamConstr.dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:02:07.193378+00:00
-- url     : https://prove2.me/theorems/93a3b6f4-a2ea-5a7b-8265-d21e77f556ce
-- title:
--   Fam Constr: dual
-- statement:
--   The Fam Constr construction uses the dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFamilyInjectiveModelFacts.lean#L115-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFamilyInjectiveModelFacts.lean#L115-L164

import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_de.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AffineGenerators
import Definitions.hex_95.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFacts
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamConstr
variable (o : Type) [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
variable {x : (Σ k, ι k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.Num.FamConstr.dual {m : ℕ} {L : (∀ k, ι k) → AddSubgroup (Fin m → Ω)} (hL : IsLatFamily o x L)
    (hfg : ∀ c, mseg x c ≠ 0 → ∃ S : Finset (Fin m → Ω), (S : Set (Fin m → Ω)) ⊆ L c ∧
      L c ≤ spanOver (chartRing o (mseg x) c) (S : Set (Fin m → Ω))) :
    IsLatFamily o x fun c => dotDual (chartRing o (mseg x) c) (L c) := by sorry
