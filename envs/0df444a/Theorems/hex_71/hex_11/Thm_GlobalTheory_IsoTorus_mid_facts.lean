-- Prove2me | Theorems.hex_71.hex_11.Thm_GlobalTheory_IsoTorus_mid_facts
-- name    : GlobalTheory.IsoTorus.mid_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:14:32.19969+00:00
-- url     : https://prove2.me/theorems/71116eb9-4733-5147-90b2-c16537cc660d
-- title:
--   Iso Torus: mid facts
-- statement:
--   The Iso Torus construction uses the mid facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicSplitTorusIwasawaUnitaryGroup.lean#L276-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicSplitTorusIwasawaUnitaryGroup.lean#L276-L318

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}

theorem GlobalTheory.IsoTorus.mid_facts {J P : Matrix (Fin n) (Fin n) ℂ} (hJ : J * J = 1) (hJ' : Jᴴ = J)
    (h : Pᴴ = P) (h' : P * P = P) (hi : P * J * P = 0) :
    (mid J P)ᴴ = mid J P ∧ mid J P * mid J P = mid J P ∧ J * mid J P = mid J P ∧ mid J P * J = mid J P ∧
      P * mid J P = 0 ∧ mid J P * P = 0 ∧
      (mid J P).trace = (1 / 2 : ℂ) * (1 + J).trace - P.trace := by sorry
