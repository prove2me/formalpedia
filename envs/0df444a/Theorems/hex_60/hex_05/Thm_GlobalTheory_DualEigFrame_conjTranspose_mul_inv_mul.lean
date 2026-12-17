-- Prove2me | Theorems.hex_60.hex_05.Thm_GlobalTheory_DualEigFrame_conjTranspose_mul_inv_mul
-- name    : GlobalTheory.DualEigFrame.conjTranspose_mul_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:18:45.3575+00:00
-- url     : https://prove2.me/theorems/6005ec1d-6e98-5142-bc49-a1976f58fa15
-- title:
--   Dual Eig Frame: conj Transpose mul inv mul
-- statement:
--   The Dual Eig Frame construction uses the conj Transpose mul inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean#L33-L51

import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_49.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEigenHodgeMetric
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualEigFrame
open Matrix

theorem GlobalTheory.DualEigFrame.conjTranspose_mul_inv_mul {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix (Fin g) κ ℂ)
    (hP : Function.Injective P.mulVec) (Q R : Matrix κ κ ℂ) (hRQ : R * Q = 1) (Gm : Matrix (Fin g) (Fin g) ℂ)
    (hu : IsUnit Gm.det) (hG : Gm = P * Q * Pᴴ) : Pᴴ * Gm⁻¹ * P = R := by sorry
