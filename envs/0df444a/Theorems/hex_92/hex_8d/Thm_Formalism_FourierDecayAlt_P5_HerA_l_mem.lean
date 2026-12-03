-- Prove2me | Theorems.hex_92.hex_8d.Thm_Formalism_FourierDecayAlt_P5_HerA_l_mem
-- name    : Formalism.FourierDecayAlt.P5.HerA.l_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:40:50.098038+00:00
-- url     : https://prove2.me/theorems/928dc8b2-953b-5e2a-b821-a94b74a2c761
-- title:
--   Her A: l mem
-- statement:
--   The Her A construction uses the l mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean#L134-L141

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}

theorem Formalism.FourierDecayAlt.P5.HerA.l_mem (L : LevelData A r) (st : Start A) (f : FrameData S A) (hf : IsFrame L f) (hC : Cl 𝒜 st f)
    (hz : ∀ g ∈ zfns L, g ∈ 𝒜) {Y : ℂ} (hY : star Y = Y) (hYs : Y ∈ st.inv) (h0 : Y ∈ f.inv)
    (h1 : Y + 1 ∈ f.inv) : f.l L Y ∈ entSub 𝒜 := by sorry
