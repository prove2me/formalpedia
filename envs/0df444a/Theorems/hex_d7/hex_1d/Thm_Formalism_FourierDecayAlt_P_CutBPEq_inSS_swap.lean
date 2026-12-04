-- Prove2me | Theorems.hex_d7.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutBPEq_inSS_swap
-- name    : Formalism.FourierDecayAlt.P.CutBPEq.inSS_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:05:58.700102+00:00
-- url     : https://prove2.me/theorems/d71d1c68-5d6f-5fb4-a781-5cbc39ee7ca9
-- title:
--   Cut BPEq: in SS swap
-- statement:
--   The Cut BPEq construction uses the in SS swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CellIdentityShifted.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CellIdentityShifted.lean#L30-L32

import Definitions.hex_a0.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmBpAtEqOfShiftR
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_f0.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CellIdentityShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq Wq' : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']

theorem Formalism.FourierDecayAlt.P.CutBPEq.inSS_swap (Ds : B.RealPlaceData k r Wp Wq) (Ds' : B.RealPlaceData k r Wp Wq') (hz : Ds'.z = Ds.z)
    (hz' : Ds'.z' = Ds.z') (q : B.SS k r) : Ds'.inSS q ↔ Ds.inSS q := by sorry
