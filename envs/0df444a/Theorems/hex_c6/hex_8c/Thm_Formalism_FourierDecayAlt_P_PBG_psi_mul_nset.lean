-- Prove2me | Theorems.hex_c6.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBG_psi_mul_nset
-- name    : Formalism.FourierDecayAlt.P.PBG.psi_mul_nset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:57:54.346893+00:00
-- url     : https://prove2.me/theorems/c68cd112-2d76-4766-92ab-b8b38f19dfe7
-- title:
--   PBG: psi mul nset
-- statement:
--   The PBG construction uses the psi mul nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SigmaFiniteOfHaar.lean#L17-L21

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBG.psi_mul_nset (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (c : ℂ) {g h : B.Mat k r}
    (hg : g ∈ QuantumDeterminants.Nset k r) (hh : h ∈ QuantumDeterminants.Nset k r) : psi k r z c (g * h) = psi k r z c g * psi k r z c h := by sorry
