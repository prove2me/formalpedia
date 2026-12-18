-- Prove2me | Theorems.hex_d9.hex_53.Thm_GlobalTheory_OmegaRankGen_relDim_eq_of_card
-- name    : GlobalTheory.OmegaRankGen.relDim_eq_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:48:24.812576+00:00
-- url     : https://prove2.me/theorems/d95388e7-213e-522b-9faf-2e138b55cd19
-- title:
--   Omega Rank Gen: rel Dim eq of card
-- statement:
--   The Omega Rank Gen construction uses the rel Dim eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaRankOfTorsionCount.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaRankOfTorsionCount.lean#L33-L61

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_14.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentialsStatement
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_91.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLESecEpsZeroEpsFn
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRankOfTorsionCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.OmegaRankGen

theorem GlobalTheory.OmegaRankGen.relDim_eq_of_card (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K]
    (G : Over (Sp R)) [GrpObj G] (hG : IsSemiAbelian G)
    (hP : IsProper (pullback.snd G.hom (spMap (algebraMap R K)))) (d : ℕ) (hd : SmoothOfRelativeDimension d G.hom)
    (p g : ℕ) (hp : p.Prime) (hc : Nat.card (Tors G p K) = p ^ (2 * g)) : d = g := by sorry
