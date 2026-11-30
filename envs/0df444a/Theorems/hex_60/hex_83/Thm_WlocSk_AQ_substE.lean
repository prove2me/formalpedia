-- Prove2me | Theorems.hex_60.hex_83.Thm_WlocSk_AQ_substE
-- name    : WlocSk.AQ.substE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:19:43.328472+00:00
-- url     : https://prove2.me/theorems/6083fea5-0a1d-543b-95d9-1d6f14f4d93d
-- title:
--   AQ: subst E
-- statement:
--   The AQ construction uses the subst E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean#L291-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean#L291-L344

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}

theorem WlocSk.AQ.substE (hSG : SGrp) (hWR : WRightInv) (hNU : NUnimod) (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN)
    {h m : Mat k r} (hh : h ∈ Formalism.QuantumDeterminants.UWset k r z) (hm : m ∈ Formalism.QuantumDeterminants.Nset k r) :
    ∃ E : (Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r) ≃ᵐ (Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r),
      (μW.prod μN).map E = μW.prod μN ∧
      ∀ p, Matrix.of (E p).1 * Matrix.of (E p).2 * (h * m) = Matrix.of p.1 * Matrix.of p.2 := by sorry
