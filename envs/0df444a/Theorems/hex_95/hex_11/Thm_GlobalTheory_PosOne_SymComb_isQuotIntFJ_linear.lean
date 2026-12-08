-- Prove2me | Theorems.hex_95.hex_11.Thm_GlobalTheory_PosOne_SymComb_isQuotIntFJ_linear
-- name    : GlobalTheory.PosOne.SymComb.isQuotIntFJ_linear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:20:29.865643+00:00
-- url     : https://prove2.me/theorems/95117cee-c7f3-5a4e-87b7-957c9b25480a
-- title:
--   Sym Comb: is Quot Int FJ linear
-- statement:
--   The Sym Comb construction uses the is Quot Int FJ linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricDoubleIntegralFiniteCombination.lean#L20-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymmetricDoubleIntegralFiniteCombination.lean#L20-L67

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenberg
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilSourceActionAndSmooth
import Definitions.hex_39.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralLinear
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProperTriple
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzFourierTransformPiSurjectiveSchwartzBruh
import Definitions.hex_da.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricDoubleIntegralFiniteCombination
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_0a.hex_9a.Thm_GlobalTheory_RootEx_Unfolding_orbit_locallyConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal opEFJ IsQuotIntFJ)
noncomputable section
open GlobalTheory GlobalTheory.PosOne GlobalTheory.PosOne.SymComb
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory.RootEx.Unfolding (opL orbit_locallyConstant)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.PosOne.SymComb.isQuotIntFJ_linear {n : Type} [Fintype n] [DecidableEq n] {c ρ : ℕ} (hp : 1 ≤ ρ) (hpc : ρ < c)
    (ν : Measure k) [ν.IsAddHaarMeasure] (μX : Measure (GL n k)) [μX.IsHaarMeasure]
    (μG : Measure (GL (n ⊕ Fin c) k)) [μG.IsHaarMeasure] {f f' : GL (n ⊕ Fin c) k → ℂ} (a : ℂ) {z z' : ℂ} :
    IsQuotIntFJ ν μX μG ρ f z → IsQuotIntFJ ν μX μG ρ f' z' →
      IsQuotIntFJ ν μX μG ρ (fun h => a * f h + f' h) (a * z + z') := by sorry
