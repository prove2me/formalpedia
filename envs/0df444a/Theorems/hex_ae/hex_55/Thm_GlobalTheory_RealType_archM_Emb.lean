-- Prove2me | Theorems.hex_ae.hex_55.Thm_GlobalTheory_RealType_archM_Emb
-- name    : GlobalTheory.RealType.archM_Emb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:39:38.490135+00:00
-- url     : https://prove2.me/theorems/ae550370-7fdc-54ca-b8ff-485c3ccf66b1
-- title:
--   Real Type: arch M Emb
-- statement:
--   The Real Type construction uses the arch M Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsRealFnNeZero.lean#L198-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsRealFnNeZero.lean#L198-L213

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.CoefModel (realGL)
open GlobalTheory.AutMult (toFin toInf)
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.RealType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε)
variable {θ : InfFam D} (hθ : IsInfFam θ)
include hθ

theorem GlobalTheory.RealType.archM_Emb (h : GA D A) (τ : D.what₂.Tau) :
    Formalism.L2.Pj.archM B (θ τ) (stabilizerEmbedding d h) * (frameMat B A d.ι).map (tauE D τ) =
      (frameMat B A d.ι).map (tauE D τ) * Formalism.L2.Pj.archM A (θ τ) h ∧
    Formalism.L2.Pj.archM B (θ τ) (stabilizerEmbedding d h) * d.a.map (tauE D τ) = d.a.map (tauE D τ) := by sorry
