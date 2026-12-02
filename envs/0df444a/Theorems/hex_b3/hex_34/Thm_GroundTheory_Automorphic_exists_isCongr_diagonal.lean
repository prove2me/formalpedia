-- Prove2me | Theorems.hex_b3.hex_34.Thm_GroundTheory_Automorphic_exists_isCongr_diagonal
-- name    : GroundTheory.Automorphic.exists_isCongr_diagonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:00.199545+00:00
-- url     : https://prove2.me/theorems/b3343949-9b2d-5b12-9bdf-d2cfb196c86d
-- title:
--   Automorphic: exists is Congr diagonal
-- statement:
--   The Automorphic construction uses the exists is Congr diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L216-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L216-L222

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]

theorem GroundTheory.Automorphic.exists_isCongr_diagonal [Algebra.IsSeparable F A] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) A) (hH : IsHermitianFor (conjHom F A) H) (hu : IsUnit H.det) :
    ∃ c : Fin n → Fˣ, IsCongr (conjHom F A) (diagonal fun i => algebraMap F A (c i)) H := by sorry
