-- Prove2me | Theorems.hex_67.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_exists_ratEval_val
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.exists_ratEval_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:26:47.951333+00:00
-- url     : https://prove2.me/theorems/67c8ed05-a928-5d41-b6d9-ccd2ad80bbdf
-- title:
--   Mdl: exists rat Eval val
-- statement:
--   The Mdl construction uses the exists rat Eval val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryPointsCoords.lean#L29-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryPointsCoords.lean#L29-L56

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_7d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplex
import Definitions.hex_ca.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.exists_ratEval_val {Ω : Type} [Field Ω] {N : ℕ} {S : Subring Ω} (φ : S →+* ℂ) (x : Fin (N + 1) → Ω)
    (c : Fin (N + 1)) (r : Fin (N + 1) → ℂ) (hreg : ∀ i, x i / x c ∈ S) (hval : ∀ i, φ ⟨_, hreg i⟩ = r i)
    (G : MRing (fun _ : Unit => Fin (N + 1))) :
    ∃ ha : ratEval x c G ∈ S, φ ⟨_, ha⟩ =
      MvPolynomial.eval (fun p : (Σ _ : Unit, Fin (N + 1)) => r p.2) (MvPolynomial.map (Int.castRingHom ℂ) G) := by sorry
