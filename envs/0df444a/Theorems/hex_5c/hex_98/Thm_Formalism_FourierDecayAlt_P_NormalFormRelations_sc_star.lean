-- Prove2me | Theorems.hex_5c.hex_98.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_star
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.sc_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:37:38.057089+00:00
-- url     : https://prove2.me/theorems/5c986c71-aa8f-5cbd-bc75-58fa85f950da
-- title:
--   Normal Form Relations: sc star
-- statement:
--   The Normal Form Relations construction uses the sc star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L31-L34

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.sc_star (w : (MA.DQ P).Pr) : star (MA.sc P (MA.DQ P) w) = MA.sc P (MA.DQ P) (star w) := by sorry
