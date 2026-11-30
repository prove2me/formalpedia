-- Prove2me | Theorems.hex_5a.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBF_form_single_right
-- name    : Formalism.FourierDecayAlt.P.PBF.form_single_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:52:41.782125+00:00
-- url     : https://prove2.me/theorems/5afa90b2-8326-59a6-a138-284ac92b1b67
-- title:
--   PBF: form single right
-- statement:
--   The PBF construction uses the form single right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairLevZeroIndep.lean#L146-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PairLevZeroIndep.lean#L146-L158

import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
import Definitions.hex_e8.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairLevStarMul
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form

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
  (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
  (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π') (μ : MeasureTheory.Measure (Mt P.k P.r))
  (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)

theorem Formalism.FourierDecayAlt.P.PBF.form_single_right (μ : MeasureTheory.Measure (Mt P.k P.r)) (a : Ix S)
    (x : Ix S → RadSp P.k P.r z z' π π') (Ψ : RadSp P.k P.r z z' π π') (c : Fin P.r → ℂ) :
    form μ 0 x (Pi.single a Ψ) c = pairLev μ 0 (x a) Ψ c := by sorry
