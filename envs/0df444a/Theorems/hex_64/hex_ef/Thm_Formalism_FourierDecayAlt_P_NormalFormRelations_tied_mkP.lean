-- Prove2me | Theorems.hex_64.hex_ef.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tied_mkP
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.tied_mkP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:47.361918+00:00
-- url     : https://prove2.me/theorems/64efbe18-0057-5159-855c-c6cddcd1f963
-- title:
--   Normal Form Relations: tied mk P
-- statement:
--   The Normal Form Relations construction uses the tied mk P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L92-L93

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
variable {P : M.Par} {V : Type} [AddCommGroup V] [Module ℂ V] (τ : V →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT))
variable {τ}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.tied_mkP {X Xs : Module.End ℂ V} {am : MA.A P (MA.DQ P)} (h : IsIntertwinedEndomorphism τ X am) (hs : IsIntertwinedEndomorphism τ Xs (star am)) :
    (intertwiningRelation τ).r (Q.mkP X Xs) am := by sorry
