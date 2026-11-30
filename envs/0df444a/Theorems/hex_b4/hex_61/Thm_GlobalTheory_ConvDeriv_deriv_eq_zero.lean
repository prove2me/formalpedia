-- Prove2me | Theorems.hex_b4.hex_61.Thm_GlobalTheory_ConvDeriv_deriv_eq_zero
-- name    : GlobalTheory.ConvDeriv.deriv_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:10.829958+00:00
-- url     : https://prove2.me/theorems/b46171f6-0c93-51a2-a71e-7d3098f0a2f0
-- title:
--   Conv Deriv: deriv eq zero
-- statement:
--   The Conv Deriv construction uses the deriv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L18-L26

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ConvDeriv.deriv_eq_zero {c : ℝ → G} (hc : Continuous c) (h0 : c 0 = 1) {ψ ψ' : G → ℂ}
    (hd : ∀ y, HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' y) 0) {y : G} (hy : y ∉ tsupport ψ) : ψ' y = 0 := by sorry
