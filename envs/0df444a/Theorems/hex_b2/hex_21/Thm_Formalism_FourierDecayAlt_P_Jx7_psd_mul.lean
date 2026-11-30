-- Prove2me | Theorems.hex_b2.hex_21.Thm_Formalism_FourierDecayAlt_P_Jx7_psd_mul
-- name    : Formalism.FourierDecayAlt.P.Jx7.psd_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:45:58.92519+00:00
-- url     : https://prove2.me/theorems/b2215d36-e3ee-4612-b0a4-7590c3b67de3
-- title:
--   Jx7: psd mul
-- statement:
--   The Jx7 construction uses the psd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JointInstanceTheoremA.lean#L829-L832
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JointInstanceTheoremA.lean#L829-L832

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx7
open scoped ComplexOrder ComplexConjugate Matrix
variable {α : Type} {F : Finset α}

theorem Formalism.FourierDecayAlt.P.Jx7.psd_mul {k k' : α → α → ℂ} (hk : TB.PSDOn F k) (hk' : TB.PSDOn F k') :
    TB.PSDOn F (fun x y => k x y * k' x y) := by sorry
