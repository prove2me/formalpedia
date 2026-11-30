-- Prove2me | Theorems.hex_9f.hex_4e.Thm_GlobalTheory_GelfCentral_ewordS_SU
-- name    : GlobalTheory.GelfCentral.ewordS_SU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:48:30.19724+00:00
-- url     : https://prove2.me/theorems/9f4e1edb-a032-5f0e-baa6-d8914385cbad
-- title:
--   Gelf Central: eword S SU
-- statement:
--   The Gelf Central construction uses the eword S SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandOperatorExtension.lean#L243-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandOperatorExtension.lean#L243-L248

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecialStatement
import Definitions.hex_a7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroupStatement
import Definitions.hex_63.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixUnitDerivEqTraceFreeAddDegreeStatement
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansionStatement
import Definitions.hex_1c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandOperatorExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GelfCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.GelfCentral.ewordS_SU {ε : Fin n → Bool} {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (h : ∀ g ∈ SUset ε, G₁ g = G₂ g) (w : List (Fin n × Fin n)) :
    ∀ g ∈ SUset ε, EwordS ε w G₁ g = EwordS ε w G₂ g := by sorry
