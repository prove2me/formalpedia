-- Prove2me | Theorems.hex_78.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutBP_corS_of_apx
-- name    : Formalism.FourierDecayAlt.P.CutBP.corS_of_apx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:01:34.646083+00:00
-- url     : https://prove2.me/theorems/782a3821-e9de-5c10-9fab-0d210a89c2a4
-- title:
--   Cut BP: cor S of apx
-- statement:
--   The Cut BP construction uses the cor S of apx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean#L123-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutDec.lean#L123-L166

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.corS_of_apx (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ)
    (Λ : ℝ) (K N : ℕ) (C₂ : ℝ) (hC : ∀ n, TBB.CorS p nn (apx G n) Y Λ K N C₂) (hT : LimTopN p nn G)
    (hZ : LimZeroN p nn G Y N) : TBB.CorS p nn G Y Λ K N C₂ := by sorry
