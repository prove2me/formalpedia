-- Prove2me | Theorems.hex_4e.hex_d5.Thm_GlobalTheory_Mem_LiftTheta_exists_form
-- name    : GlobalTheory.Mem.LiftTheta.exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:33:28.365091+00:00
-- url     : https://prove2.me/theorems/4ed57bb5-d863-5582-ac32-d02b2c74706c
-- title:
--   Lift Theta: exists form
-- statement:
--   The Lift Theta construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftMatrixComputesLiftRational.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftMatrixComputesLiftRational.lean#L35-L58

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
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
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {N H : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]
omit [NumberField K]

theorem GlobalTheory.Mem.LiftTheta.exists_form {d : ℕ} (e : N →ₗ[ℂ] H) (he : Function.Injective e) (w : (Fin d → K) →ₛₗ[σ] H)
    (hli : LinearIndependent ℂ fun k => w (Pi.single k 1))
    (hsp : Submodule.span ℂ (Set.range fun k => w (Pi.single k 1)) = LinearMap.range e) :
    ∃ j : (Fin d → K) →ₛₗ[σ] N, (∀ y, e (j y) = w y) ∧ (LinearIndependent ℂ fun k => j (Pi.single k 1)) ∧
      Submodule.span ℂ (Set.range fun k => j (Pi.single k 1)) = ⊤ := by sorry
