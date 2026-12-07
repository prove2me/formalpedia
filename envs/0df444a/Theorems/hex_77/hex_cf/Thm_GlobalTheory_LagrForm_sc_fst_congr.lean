-- Prove2me | Theorems.hex_77.hex_cf.Thm_GlobalTheory_LagrForm_sc_fst_congr
-- name    : GlobalTheory.LagrForm.sc_fst_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:07.486273+00:00
-- url     : https://prove2.me/theorems/77cf4088-6af4-59be-8a2e-205f50bac057
-- title:
--   Lagr Form: sc fst congr
-- statement:
--   The Lagr Form construction uses the sc fst congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeDistributionContinuous.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeDistributionContinuous.lean#L119-L122

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeDistributionContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {r : ℕ}

theorem GlobalTheory.LagrForm.sc_fst_congr (u : Fin r → (κ → F) × (κ → F)) (x x' : Fin r → AF F) (h : ∀ j, (x j).1 = (x' j).1) :
    (sc u x).1 = (sc u x').1 := by sorry
