-- Prove2me | Theorems.hex_7a.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_gram_posDef
-- name    : GlobalTheory.CompanionTheory.Ar.GrNorm.gram_posDef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:18:03.41261+00:00
-- url     : https://prove2.me/theorems/7af3b9f3-bfde-5b56-ab16-0c51771d33a2
-- title:
--   Gr Norm: gram pos Def
-- statement:
--   The Gr Norm construction uses the gram pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorFlag.lean#L158-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptInteriorFlag.lean#L158-L174

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_3f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExistsStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Theorems.hex_c5.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_gram_posDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GrNorm
open scoped ComplexOrder Matrix
variable {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.GrNorm.gram_posDef {V : Type} [AddCommGroup V] [Module ℂ V] (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hh : ∀ v w, h w v = starRingEnd ℂ (h v w)) (hp : ∀ v, v ≠ 0 → 0 < (h v v).re) (v : Fin r → V)
    (hv : LinearIndependent ℂ v) : (Matrix.of fun p q => h (v p) (v q)).PosDef := by sorry
