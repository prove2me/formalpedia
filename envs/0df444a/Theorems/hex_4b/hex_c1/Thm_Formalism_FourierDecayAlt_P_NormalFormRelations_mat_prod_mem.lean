-- Prove2me | Theorems.hex_4b.hex_c1.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mat_prod_mem
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.mat_prod_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:28:50.041781+00:00
-- url     : https://prove2.me/theorems/4bc1cca2-02ad-5ce0-bfc2-214bd91840d6
-- title:
--   Normal Form Relations: mat prod mem
-- statement:
--   The Normal Form Relations construction uses the mat prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/ModelLoc.lean#L100-L112

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.mat_prod_mem {A : Type} [Ring A] [Algebra ℂ A] (B : Subalgebra ℂ A) (l : List (Matrix (Fin 2) (Fin 2) A))
    (h : ∀ X ∈ l, ∀ i j, X i j ∈ B) : ∀ i j, l.prod i j ∈ B := by sorry
