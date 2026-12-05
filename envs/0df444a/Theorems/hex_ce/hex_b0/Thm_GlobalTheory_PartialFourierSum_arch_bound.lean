-- Prove2me | Theorems.hex_ce.hex_b0.Thm_GlobalTheory_PartialFourierSum_arch_bound
-- name    : GlobalTheory.PartialFourierSum.arch_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:28:52.98885+00:00
-- url     : https://prove2.me/theorems/ceb0a258-85c3-59b3-b766-7ff051e8745c
-- title:
--   Partial Fourier Sum: arch bound
-- statement:
--   The Partial Fourier Sum construction uses the arch bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummablePartialFourierAdelicSchwartzRationalPair.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummablePartialFourierAdelicSchwartzRationalPair.lean#L101-L109

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictTranslatedDiagonalMem
import Definitions.hex_13.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSecondVariableRapidDecayStatement
import Definitions.hex_85.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummablePartialFourierAdelicSchwartzRationalPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct FourierTransform
open MeasureTheory GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.PartialFourierSum
open GroundTheory.Global NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.PartialFourierSum.arch_bound (f : SchwartzMap (κ ⊕ κ → mixedSpace F) ℂ) (k : ℕ) :
    ∃ C : ℝ, ∀ u v : κ → mixedSpace F, ‖mixedFourierPi F (fun t => f (Sum.elim (t + u) t)) v‖ ≤
      C * (((1 + ‖u‖) ^ k)⁻¹ * ((1 + ‖toEuclidPiConj F v‖) ^ k)⁻¹) := by sorry
