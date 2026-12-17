-- Prove2me | Theorems.hex_49.hex_4d.Thm_P2M_GlobalTheory_LineNorm_Chart_eval__homog_0d93e0c95113
-- name    : P2M_GlobalTheory_LineNorm_Chart_eval__homog_0d93e0c95113
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:15:35.99468+00:00
-- url     : https://prove2.me/theorems/494d87ec-cb4c-5b58-ac8d-4ad517669fb5
-- title:
--   P2 M Global Theory Line Norm Chart eval  homog 0d93e0c95113: P2 M Global Theory Line Norm Chart eval  homog 0d93e0c95113
-- statement:
--   The P2 M Global Theory Line Norm Chart eval  homog 0d93e0c95113 construction uses the P2 M Global Theory Line Norm Chart eval  homog 0d93e0c95113 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TangentSectionsOnNormalModel.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TangentSectionsOnNormalModel.lean#L59-L68

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocallyStatement
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasisStatement
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Chart
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.LieMet

theorem P2M_GlobalTheory_LineNorm_Chart_eval__homog_0d93e0c95113 {A R σ : Type} [CommRing A] [CommRing R] (φ : A →+* R) {P : MvPolynomial σ A} {d : ℕ}
    (hP : P.IsHomogeneous d) (c : R) (x : σ → R) :
    MvPolynomial.eval₂ φ (fun s => c * x s) P = c ^ d * MvPolynomial.eval₂ φ x P := by sorry

alias «GlobalTheory».«LineNorm».«Chart».«eval₂_homog» := P2M_GlobalTheory_LineNorm_Chart_eval__homog_0d93e0c95113
