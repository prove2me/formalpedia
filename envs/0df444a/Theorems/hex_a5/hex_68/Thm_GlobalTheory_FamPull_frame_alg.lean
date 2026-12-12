-- Prove2me | Theorems.hex_a5.hex_68.Thm_GlobalTheory_FamPull_frame_alg
-- name    : GlobalTheory.FamPull.frame_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:18:53.970768+00:00
-- url     : https://prove2.me/theorems/a568e0c5-48a2-53cf-a8b0-5ffc7e3553c9
-- title:
--   Fam Pull: frame alg
-- statement:
--   The Fam Pull construction uses the frame alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L374-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L374-L391

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open GlobalTheory.ArcPull
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} {hD : IsPullDeg φ D D'} {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
open GlobalTheory.UT GlobalTheory.UT.SymFrame

theorem GlobalTheory.FamPull.frame_alg {U : Type} [CommGroup U] (N : ℕ) {w w' s s' ν ν' κ κ' ψ ψ' ρ ρ' o b c d : U}
    (hw : w = o ^ N * (b ^ N)⁻¹ * w') (hs : s = d⁻¹ * c * b * o⁻¹ * s')
    (hν : ν = d * c⁻¹ * b ^ (-(2 * (N : ℤ) + 1)) * o ^ (2 * (N : ℤ) + 1) * ν')
    (hκ : κ = b ^ ((N : ℤ) ^ 2) * c⁻¹ * o ^ (1 - (N : ℤ) ^ 2) * κ') (hψ : ψ = c⁻¹ * ψ') (hρ : ρ = o * ρ') :
    (w ^ 2 = s * ν ∧ w ^ N * κ = ψ * ρ) ↔ (w' ^ 2 = s' * ν' ∧ w' ^ N * κ' = ψ' * ρ') := by sorry
