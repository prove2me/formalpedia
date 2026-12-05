-- Prove2me | Theorems.hex_56.hex_20.Thm_CompanionTheory_WaveGrid_Coef_kfin_ffkb
-- name    : CompanionTheory.WaveGrid.Coef.kfin_ffkb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:23.138637+00:00
-- url     : https://prove2.me/theorems/5620a744-b57b-5803-99f5-7f9980b7fff3
-- title:
--   Coef: kfin ffkb
-- statement:
--   The Coef construction uses the kfin ffkb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/CoefFacts.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/CoefFacts.lean#L70-L79

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_1f.hex_05.Def_CompanionTheory_AutomorphicTheory_BesselSmoothness_BesselSmoothOf
import Definitions.hex_86.hex_bf.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EqShift
import Definitions.hex_69.hex_76.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefFacts
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep CompanionTheory.LimBd.Main
open scoped InnerProductSpace

theorem CompanionTheory.WaveGrid.Coef.kfin_ffkb {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    [CompleteSpace Wp] (hK : PI.KFinSmooth) (hS : CoefSmooth) (hE : CoefEig) (hB : SmoothKB)
    (p : KB.Pl P Wp Wq) {ε : Fin (2 * P.r + P.k + 1) → Bool} {μ : Fin (2 * P.r + P.k + 1) → ℝ}
    {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hf : KFinDSCoef ε μ f) {A : ℝ}
    (hA : ∀ m, m ≤ CompanionTheory.JfS.NN P.k P.r → JF.TransportedAlt P.k P.r A m) (hcc : ∀ m : ℕ, B.InCC A m f) :
    B.JF p.T.base f ∈ FFKB p := by sorry
