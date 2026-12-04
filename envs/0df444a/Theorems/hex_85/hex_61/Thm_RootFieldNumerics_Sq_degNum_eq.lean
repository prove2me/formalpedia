-- Prove2me | Theorems.hex_85.hex_61.Thm_RootFieldNumerics_Sq_degNum_eq
-- name    : RootFieldNumerics.Sq.degNum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T03:12:06.905965+00:00
-- url     : https://prove2.me/theorems/85615060-8cb9-562e-bbaf-2b1f17079782
-- title:
--   Sq: deg Num eq
-- statement:
--   The Sq construction uses the deg Num eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AevalEqZeroOfMem.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AevalEqZeroOfMem.lean#L168-L173

import Definitions.hex_37.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDim
import Definitions.hex_c4.hex_a9.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushUnit
import Definitions.hex_56.hex_23.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushNumEq
import Definitions.hex_a2.hex_4b.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushMap
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompat
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_9c.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeGenericOfDegree
import Definitions.hex_45.hex_36.Def_Development_WeilBound_CoreStatements_FlagImmersions_AevalEqZeroOfMem
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Sq
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp SheetDecomposition
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CoordinateConeArithVar
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
variable {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
variable {L : Type} [Field L] [CharZero L]
open Classical

theorem RootFieldNumerics.Sq.degNum_eq (hI : PB.Inputs) {d : ℕ} {σ : Type} {S : PB.AnSys d σ} {P : Ideal (MRing ι)} (Re : PB.Realis S P)
    (w : Fin d → σ) :
    (Re.deg : ℝ) * S.degNum w =
      (NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ))) fun j => (Re.ref (w j)).a : ℤ) := by sorry
