-- Prove2me | Theorems.hex_93.hex_0b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tiedOp_neg_sc
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.tiedOp_neg_sc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:50:26.379841+00:00
-- url     : https://prove2.me/theorems/930bd536-8d78-5311-be36-87b9b8561ec9
-- title:
--   Normal Form Relations: tied Op neg sc
-- statement:
--   The Normal Form Relations construction uses the tied Op neg sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L95-L98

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

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.tiedOp_neg_sc {X : Module.End ℂ V} {w w' : (MA.DQ P).Pr} (h : IsIntertwinedEndomorphism τ X (MA.sc P (MA.DQ P) w))
    (hw : w'.1 = -w.1) : IsIntertwinedEndomorphism τ (-X) (MA.sc P (MA.DQ P) w') := by sorry
