-- Prove2me | Theorems.hex_bc.hex_72.Thm_GlobalTheory_ThetaOppParab_negOp_schr
-- name    : GlobalTheory.ThetaOppParab.negOp_schr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:21:11.918385+00:00
-- url     : https://prove2.me/theorems/bc728812-638b-5d92-b38a-3b12bc8a8d41
-- title:
--   Theta Opp Parab: neg Op schr
-- statement:
--   The Theta Opp Parab construction uses the neg Op schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaSumDoubledWeilAntidiagonalInvariant.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicThetaSumDoubledWeilAntidiagonalInvariant.lean#L66-L69

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_a3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizerStatement
import Definitions.hex_e3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumDoubledWeilAntidiagonalInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaOppParab
variable {κ : Type}
variable (F : Type) [Field F] [NumberField F]
open scoped Classical

theorem GlobalTheory.ThetaOppParab.negOp_schr [Fintype κ] (ψ : AddChar (AF F) ℂ) (w : (κ ⊕ κ → AF F) × (κ ⊕ κ → AF F)) (φ : (κ ⊕ κ → AF F) → ℂ) :
    negOp F (schr ψ w φ) = schr ψ (negSnd w.1, negSnd w.2) (negOp F φ) := by sorry
