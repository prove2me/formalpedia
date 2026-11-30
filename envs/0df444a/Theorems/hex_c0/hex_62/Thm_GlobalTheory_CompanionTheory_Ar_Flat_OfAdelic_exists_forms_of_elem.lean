-- Prove2me | Theorems.hex_c0.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OfAdelic_exists_forms_of_elem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.exists_forms_of_elem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:04.905824+00:00
-- url     : https://prove2.me/theorems/c0625db8-b3db-4909-93a2-42a431d8413f
-- title:
--   Of Adelic: exists forms of elem
-- statement:
--   The Of Adelic construction uses the exists forms of elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BirationalLatticeHeightFormula.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BirationalLatticeHeightFormula.lean#L53-L73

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.OfAdelic.exists_forms_of_elem {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} (hO : OverInt y φ) {α : F} (hα : α ≠ 0) :
    ∃ (d : K → ℕ) (P Q : MRing ι), IsMultiHomog P d ∧ IsMultiHomog Q d ∧ aeval y Q ≠ 0 ∧
      aeval y P = φ α * aeval y Q := by sorry
