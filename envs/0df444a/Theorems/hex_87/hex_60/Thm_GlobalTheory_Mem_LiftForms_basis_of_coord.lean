-- Prove2me | Theorems.hex_87.hex_60.Thm_GlobalTheory_Mem_LiftForms_basis_of_coord
-- name    : GlobalTheory.Mem.LiftForms.basis_of_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:00.492677+00:00
-- url     : https://prove2.me/theorems/8760d02c-fa5a-5371-b89b-6115e8b0e2b1
-- title:
--   Lift Forms: basis of coord
-- statement:
--   The Lift Forms construction uses the basis of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L188-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L188-L205

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Mem.LiftForms.basis_of_coord (μ : D.what₂.Tup) (j : ℕ) {n : ℕ} (e : (Fin n → D.what₂.LL) ≃ₗ[D.what₂.LL] D.what₂.MtL μ j) :
    (LinearIndependent ℂ fun k => ((D.what₂.jMt μ j).comp e.toLinearMap) (Pi.single k 1)) ∧
      Submodule.span ℂ (Set.range fun k => ((D.what₂.jMt μ j).comp e.toLinearMap) (Pi.single k 1)) = ⊤ := by sorry
