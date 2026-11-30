-- Prove2me | Theorems.hex_96.hex_ad.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfs_gen
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:08:13.288447+00:00
-- url     : https://prove2.me/theorems/96ad8bbf-1d73-4542-a1e1-affa48180515
-- title:
--   Normal Form Relations: nfs gen
-- statement:
--   The Normal Form Relations construction uses the nfs gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L154-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean#L154-L155

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {B : Subalgebra ℂ A}
omit [StarRing A]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_gen {P : A} {n : ℕ} {b : A} (hb : b ∈ B) {h : List A} (hl : h.length = n) (hh : ∀ a ∈ h, a ∈ hats L) :
    b * P * h.prod ∈ NFs L B P n := by sorry
