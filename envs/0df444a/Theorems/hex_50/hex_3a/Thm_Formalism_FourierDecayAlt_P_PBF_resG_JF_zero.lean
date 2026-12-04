-- Prove2me | Theorems.hex_50.hex_3a.Thm_Formalism_FourierDecayAlt_P_PBF_resG_JF_zero
-- name    : Formalism.FourierDecayAlt.P.PBF.resG_JF_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:16:23.537839+00:00
-- url     : https://prove2.me/theorems/503af9ab-f772-5d06-a4d7-7d6f28537070
-- title:
--   PBF: res G JF zero
-- statement:
--   The PBF construction uses the res G JF zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PictureMemLevelZeroClass.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PictureMemLevelZeroClass.lean#L32-L35

import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
import Definitions.hex_01.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PictureMemLevelZeroClass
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
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P0 : M.Par} {T : D.LevTower P0.k P0.r Wp Wq} {j : Fin (P0.r + 1)}

theorem Formalism.FourierDecayAlt.P.PBF.resG_JF_zero {k r : ℕ} (Bs : B.RealPlaceData k r Wp Wq) (i : Fin (r + 1)) :
    resG k r i (B.JF Bs (fun _ => (0 : Wq →L[ℂ] Wp))) = 0 := by sorry
