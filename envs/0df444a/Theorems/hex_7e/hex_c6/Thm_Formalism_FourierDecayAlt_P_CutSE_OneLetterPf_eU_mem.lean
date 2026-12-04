-- Prove2me | Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_eU_mem
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.eU_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:19:47.381653+00:00
-- url     : https://prove2.me/theorems/7ec6e516-94a3-555f-8166-caf6326d38ed
-- title:
--   One Letter Pf: e U mem
-- statement:
--   The One Letter Pf construction uses the e U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L537-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L537-L542

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_91.hex_1a.Thm_Formalism_FourierDecayAlt_P5_HerA_eU_mem
import Theorems.hex_5a.hex_72.Thm_Formalism_FourierDecayAlt_P5_eU_mem
import Theorems.hex_9d.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_eU_mem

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

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.eU_mem (K : Submodule ℂ (RadSp k r z z' π π')) (a : S) (i j : Fin 2) (v : Ix S → RadSp k r z z' π π')
    (hv : ∀ b, v b ∈ K) (y : Ix S) : act (eU a i j : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v y ∈ K := by sorry
