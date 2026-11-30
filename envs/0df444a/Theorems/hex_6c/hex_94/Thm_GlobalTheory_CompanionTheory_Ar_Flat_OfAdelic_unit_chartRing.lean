-- Prove2me | Theorems.hex_6c.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_unit_chartRing
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.unit_chartRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:46:28.756561+00:00
-- url     : https://prove2.me/theorems/6c94646b-d8e0-49f4-87f5-1b64d250304c
-- title:
--   Of Adelic: unit chart Ring
-- statement:
--   The Of Adelic construction uses the unit chart Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BirationalLatticeHeightFormula.lean#L199-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BirationalLatticeHeightFormula.lean#L199-L206

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_76.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralClosurePlaceRingsDataStatement
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_fe.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BirationalLatticeHeightFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic
open UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {F : Type} [Field F] [NumberField F]
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.unit_chartRing {y : (Σ k, ι k) → Ω} (hT : CoordTie ℤ ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩))
    {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {w : Ω}
    (h : ∀ p : Cpt ξ, InChart ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) c p → unitAt ξ p w) :
    w ∈ chartRingZ y c ∧ w⁻¹ ∈ chartRingZ y c := by sorry
