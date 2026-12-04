-- Prove2me | Theorems.hex_5f.hex_39.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_form_comb
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.form_comb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:19:46.674285+00:00
-- url     : https://prove2.me/theorems/5f391967-273c-5cad-ae89-1d60f07eb05f
-- title:
--   One Letter Pf: form comb
-- statement:
--   The One Letter Pf construction uses the form comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L421-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L421-L460

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.form_comb (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (i : Fin (r + 1))
    (c1 : Fin r → ℂ) (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 : Ix S → RadSp k r z z' π π') (c d : ℂ)
    (h0 : ∀ b, x0 b ∈ lcSub k r z z' π π' ∧ y0 b ∈ lcSub k r z z' π π')
    (h1 : ∀ b, x1 b ∈ lcSub k r z z' π π' ∧ y1 b ∈ lcSub k r z z' π π')
    (h2 : ∀ b, x2 b ∈ lcSub k r z z' π π' ∧ y2 b ∈ lcSub k r z z' π π')
    (h3 : ∀ b, x3 b ∈ lcSub k r z z' π π' ∧ y3 b ∈ lcSub k r z z' π π')
    (h4 : ∀ b, x4 b ∈ lcSub k r z z' π π' ∧ y4 b ∈ lcSub k r z z' π π')
    (I1 : ∀ b, LevelSquareIntegrable μ i (x1 b) c1 ∧ LevelSquareIntegrable μ i (y1 b) c1) (I2 : ∀ b, LevelSquareIntegrable μ i (x2 b) c1 ∧ LevelSquareIntegrable μ i (y2 b) c1)
    (I3 : ∀ b, LevelSquareIntegrable μ i (x3 b) c1 ∧ LevelSquareIntegrable μ i (y3 b) c1) (I4 : ∀ b, LevelSquareIntegrable μ i (x4 b) c1 ∧ LevelSquareIntegrable μ i (y4 b) c1)
    (H : ∀ (c' : Cf r i) (g : Mt k r), hsSum x0 y0 (glue i c1 c') g =
      hsSum x1 y1 (glue i c1 c') g + c * hsSum x2 y2 (glue i c1 c') g + d * hsSum x3 y3 (glue i c1 c') g +
        d * hsSum x4 y4 (glue i c1 c') g) :
    form μ i x0 y0 c1 = form μ i x1 y1 c1 + c * form μ i x2 y2 c1 + d * form μ i x3 y3 c1 + d * form μ i x4 y4 c1 := by sorry
