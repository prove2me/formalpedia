-- Prove2me | Theorems.hex_c0.hex_27.Thm_Formalism_FourierDecayAlt_P_PBL_ptEntry_append_start
-- name    : Formalism.FourierDecayAlt.P.PBL.ptEntry_append_start
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:17:45.078876+00:00
-- url     : https://prove2.me/theorems/c0270b92-d005-5875-9f7e-438ba2d6bb1d
-- title:
--   PBL: pt Entry append start
-- statement:
--   The PBL construction uses the pt Entry append start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PtEntryAppendStart.lean#L14-L29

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

theorem Formalism.FourierDecayAlt.P.PBL.ptEntry_append_start (rest : C.LPt) : ∀ (H : C.LPt) (a b : ℕ),
    D.ptEntry (H ++ rest) (D.ptSize H + a) b = if D.ptSize H ≤ b then D.ptEntry rest a (b - D.ptSize H) else 0
  := by sorry
