-- Prove2me | Theorems.hex_d3.hex_2b.Thm_Formalism_FourierDecayAlt_P5_hsInner_add_smul_left
-- name    : Formalism.FourierDecayAlt.P5.hsInner_add_smul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T15:48:33.197324+00:00
-- url     : https://prove2.me/theorems/d32b0684-f0a0-423f-80f6-e27acf5795b4
-- title:
--   P5: hs Inner add smul left
-- statement:
--   The P5 construction uses the hs Inner add smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsInnerAddSmulRight.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsInnerAddSmulRight.lean#L17-L20

import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_92.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsInnerAddSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P5.hsInner_add_smul_left (A A' C : Wq →L[ℂ] Wp) (a : ℂ) :
    B.hsInner (A + a • A') C = B.hsInner A C + a * B.hsInner A' C := by sorry
