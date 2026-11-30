-- Prove2me | Theorems.hex_c8.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Sep_ratEval_X_mul
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep.ratEval_X_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:15:28.66958+00:00
-- url     : https://prove2.me/theorems/c8d5f0b8-deec-5c07-9987-9c59c5c4456c
-- title:
--   Sep: rat Eval X mul
-- statement:
--   The Sep construction uses the rat Eval X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryGeneratorUnit.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BoundaryGeneratorUnit.lean#L39-L41

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryGeneratorUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep
variable {Ω : Type} [Field Ω] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Sep.ratEval_X_mul (x : Fin (N + 1) → Ω) (c c' : Fin (N + 1)) (H : MRing (fun _ : Unit => Fin (N + 1))) :
    ratEval x c' (MvPolynomial.X ⟨(), c⟩ * H) = x c / x c' * ratEval x c' H := by sorry
