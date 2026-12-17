-- Prove2me | Theorems.hex_8c.hex_fc.Thm_P2M_ChowFormHeightComparison__RegularPointExistence_exists_cdvr_point_gen_77c05bc8c06f
-- name    : P2M_ChowFormHeightComparison__RegularPointExistence_exists_cdvr_point_gen_77c05bc8c06f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:34:16.706514+00:00
-- url     : https://prove2.me/theorems/8cfcd9c3-2186-5bd0-886f-46995da65059
-- title:
--   P2 M Chow Form Height Comparison  Regular Point Existence exists cdvr point gen 77c05bc8c06f: P2 M Chow Form Height Comparison  Regular Point Existence exists cdvr point gen 77c05bc8c06f
-- statement:
--   The P2 M Chow Form Height Comparison  Regular Point Existence exists cdvr point gen 77c05bc8c06f construction uses the P2 M Chow Form Height Comparison  Regular Point Existence exists cdvr point gen 77c05bc8c06f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ExistsPointOfValGen.lean#L79-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ExistsPointOfValGen.lean#L79-L286

import Mathlib
import Definitions.hex_59.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsPointOfVal
import Definitions.hex_08.hex_00.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ExistsPointOfValGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.RegularPointExistence
set_option maxHeartbeats 1000000

theorem P2M_ChowFormHeightComparison__RegularPointExistence_exists_cdvr_point_gen_77c05bc8c06f {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    (la : HeightOneSpectrum (𝓞 K)) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation Ω Γ)
    (h1 : ∀ a : 𝓞 K, ν (algebraMap K Ω (a : K)) ≤ 1)
    (h2 : ∀ a ∈ la.asIdeal, ν (algebraMap K Ω (a : K)) < 1)
    (Gn W N : Finset Ω) (hG : ∀ g ∈ Gn, ν g ≤ 1)
    (hgen : IntermediateField.adjoin K (Gn : Set Ω) = ⊤) (hN : ∀ x ∈ N, x ≠ 0) :
    ∃ (T : CDVR) (io : K →+* T.Fr) (e : ℕ) (_ : OverLa la T.V io e) (_ : T.FinRes)
      (S : Subalgebra K Ω) (ρ : S →+* T.Fr),
      (∀ a : K, ρ (algebraMap K S a) = io a) ∧ (∀ x ∈ Gn, x ∈ S) ∧ (∀ x ∈ W, x ∈ S) ∧ (∀ x ∈ N, x ∈ S) ∧
      (∀ x : S, (x : Ω) ∈ N → ρ x ≠ 0) ∧ (∀ x : S, (x : Ω) ∈ Gn → 0 ≤ vV T.V (ρ x)) ∧
      (∀ x : S, (x : Ω) ∈ Gn → ν x < 1 → ρ x ≠ 0 → 0 < vV T.V (ρ x)) := by sorry

alias «ChowFormHeightComparison₂».«RegularPointExistence».«exists_cdvr_point_gen» := P2M_ChowFormHeightComparison__RegularPointExistence_exists_cdvr_point_gen_77c05bc8c06f
