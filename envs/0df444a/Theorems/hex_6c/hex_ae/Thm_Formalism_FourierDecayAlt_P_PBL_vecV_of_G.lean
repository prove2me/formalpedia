-- Prove2me | Theorems.hex_6c.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBL_vecV_of_G
-- name    : Formalism.FourierDecayAlt.P.PBL.vecV_of_G
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:44:15.383592+00:00
-- url     : https://prove2.me/theorems/6caed4a6-b825-5880-8d76-ee4eef07b60a
-- title:
--   PBL: vec V of G
-- statement:
--   The PBL construction uses the vec V of G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L66-L70

import Definitions.hex_59.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CWConsPlus
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3c.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtEntryAppendStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}

theorem Formalism.FourierDecayAlt.P.PBL.vecV_of_G (Bs : B.RealPlaceData P.k P.r Wp Wq) (ν' : Fin (2 * P.r + P.k + 1) → ℂ) (m₀ : B.Mat P.k P.r)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Q : C.LPt)
    (hG : ¬ 0 < D.ptG (Tz P.k P.r Bs.z * Tz P.k P.r Bs.z') P.r Q) : D.vecV Bs ν' m₀ F Q = 0 := by sorry
