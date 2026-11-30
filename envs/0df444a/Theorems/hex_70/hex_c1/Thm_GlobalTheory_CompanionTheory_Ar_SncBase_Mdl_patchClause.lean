-- Prove2me | Theorems.hex_70.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_patchClause
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.patchClause
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:55:06.026163+00:00
-- url     : https://prove2.me/theorems/70c116b6-cd13-54a6-869e-119df27af2ab
-- title:
--   Mdl: patch Clause
-- statement:
--   The Mdl construction uses the patch Clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSncModelOfPatches.lean#L147-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSncModelOfPatches.lean#L147-L159

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_7d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplex
import Definitions.hex_b2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularRingDeterminesComponentStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_87.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeGivesComponentStatement
import Definitions.hex_6d.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGivesChartPrimeStatement
import Definitions.hex_66.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationsEqualBasicOpensStatement
import Definitions.hex_b1.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothAdjoinInverseStatement
import Definitions.hex_de.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisAdjoinInverseStatement
import Definitions.hex_df.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchBoundaryUnitsStatement
import Definitions.hex_78.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryGeneratorUnitStatement
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelFromLocalPatchesStatement
import Definitions.hex_ed.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsCoordsStatement
import Definitions.hex_d5.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSncModelOfPatches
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
variable {Ω : Type} [Field Ω] [CharZero Ω] {X : Scheme.{0}} {ξ : Sp Ω ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.patchClause {κ : Type} {x : κ → Ω} {e : ℕ} {B : Set (Cpt ξ)} (hT : CoordTie ℤ ξ x)
    {S : Subalgebra ℚ Ω} {z : Fin e → S} {n : ℕ} (hS : IsSncPatch (Pts ξ) (regAt ξ '' B) e S z n)
    (q : Ideal S) (hq : q.IsPrime) (p : Cpt ξ) (hl : IsLocAt S q (regAt ξ p)) :
    p ∈ B ↔ ∃ i : Fin e, (i : ℕ) < n ∧ z i ∈ q := by sorry
