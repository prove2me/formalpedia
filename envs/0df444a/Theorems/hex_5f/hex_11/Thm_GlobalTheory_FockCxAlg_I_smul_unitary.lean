-- Prove2me | Theorems.hex_5f.hex_11.Thm_GlobalTheory_FockCxAlg_I_smul_unitary
-- name    : GlobalTheory.FockCxAlg.I_smul_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:32.486581+00:00
-- url     : https://prove2.me/theorems/5f11a25c-0826-568c-b327-fb0f122363bc
-- title:
--   Fock Cx Alg: I smul unitary
-- statement:
--   The Fock Cx Alg construction uses the I smul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ComplexStructureOfInvolutionsProperties.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ComplexStructureOfInvolutionsProperties.lean#L40-L43

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f6.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComplexStructureOfInvolutionsProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockCxAlg
variable {D : D7}

theorem GlobalTheory.FockCxAlg.I_smul_unitary {n : ℕ} {G t : Matrix (Fin n) (Fin n) ℂ} (h : tᴴ * G * t = G) :
    (Complex.I • t)ᴴ * G * (Complex.I • t) = G := by sorry
