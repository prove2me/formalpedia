-- Prove2me | Theorems.hex_6e.hex_ca.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_agN_inSS
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.LT.agN_inSS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:12.274168+00:00
-- url     : https://prove2.me/theorems/6eca79fa-fb1f-5964-8761-50b89321a4a9
-- title:
--   LT: ag N in SS
-- statement:
--   The LT construction uses the ag N in SS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsAgree.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocToolsAgree.lean#L30-L38

import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.LT
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.LT.agN_inSS (Bs : B.RealPlaceData k r Wp Wq) {p : B.SS k r} (hp : Bs.inSS p) : Bs.inSS (agN p) := by sorry
