-- Prove2me | Theorems.hex_6e.hex_52.Thm_Formalism_FourierDecayAlt_P_PBF_qq_adj
-- name    : Formalism.FourierDecayAlt.P.PBF.qq_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:46:36.561253+00:00
-- url     : https://prove2.me/theorems/6e522917-0b10-5083-aa6a-ed7c1c4466f1
-- title:
--   PBF: qq adj
-- statement:
--   The PBF construction uses the qq adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SesquilinearLevelZeroPairing.lean#L121-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SesquilinearLevelZeroPairing.lean#L121-L141

import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {μ : MeasureTheory.Measure (Mt P.k P.r)}
  {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ}
  {K : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')}

theorem Formalism.FourierDecayAlt.P.PBF.qq_adj (hThm : ThmPOn (S := S) P z z' π π' μ L st K l0) (s0 : S) (Y : ℝ)
    (hw : WordOK P z z' π π' st l0 [(⟨true, s0, (Y : ℂ)⟩ : Letter ℂ S)]) (i j : Fin 2)
    (Φ Ψ : RadSp P.k P.r z z' π π') (hΦ : Φ ∈ K 0) (hΨ : Ψ ∈ K 0) :
    bet μ ((QQi L st 0 Y i j).1 Φ) Ψ = bet μ Φ ((QQi L st 0 Y j i).1 Ψ) := by sorry
