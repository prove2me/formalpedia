-- Prove2me | Theorems.hex_8f.hex_b6.Thm_GroundTheory_Automorphic_isCongr_of_det_eq_mul_norm
-- name    : GroundTheory.Automorphic.isCongr_of_det_eq_mul_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T13:11:05.155902+00:00
-- url     : https://prove2.me/theorems/8fb68eb9-a480-52d4-a1fc-7e632ac58198
-- title:
--   Automorphic: is Congr of det eq mul norm
-- statement:
--   The Automorphic construction uses the is Congr of det eq mul norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L192-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianExistenceLocal.lean#L192-L208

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
variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A] [Algebra.IsSeparable F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Automorphic.isCongr_of_det_eq_mul_norm {H H' : Matrix ι ι A} (hH : IsHermitianFor (conjHom F A) H)
    (hu : IsUnit H.det) (hH' : IsHermitianFor (conjHom F A) H') (hu' : IsUnit H'.det) {z : A}
    (hz : H'.det = H.det * (conj F A z * z)) : IsCongr (conjHom F A) H H' := by sorry
