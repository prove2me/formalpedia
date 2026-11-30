-- Prove2me | Theorems.hex_9e.hex_79.Thm_GroundTheory_Automorphic_HermitianForm_exists_toSesq_self_eq
-- name    : GroundTheory.Automorphic.HermitianForm.exists_toSesq_self_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T02:58:52.804797+00:00
-- url     : https://prove2.me/theorems/9e79ffc4-7f99-554e-a813-7716f90a5763
-- title:
--   Hermitian Form: exists to Sesq self eq
-- statement:
--   The Hermitian Form construction uses the exists to Sesq self eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianClassification.lean#L210-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianClassification.lean#L210-L228

import Mathlib
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
import Definitions.hex_63.hex_84.Def_GroundTheory_AutomorphicForms_HermitianWittExtension
import Definitions.hex_c8.hex_74.Def_GroundTheory_AutomorphicForms_HermitianSplit
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_c7.hex_99.Def_GroundTheory_LocalFields_UnramifiedHensel
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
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
open Module GroundTheory.LocalField ValuativeRel IsLocalRing Polynomial
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F}
variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
open GroundTheory.Automorphic.HermitianForm
variable {V V' : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']

theorem GroundTheory.Automorphic.HermitianForm.exists_toSesq_self_eq [FiniteDimensional E V] (h : HermitianForm F E V)
    (hV : 2 ≤ finrank E V) (c : Fˣ) : ∃ v, h.toSesq v v = algebraMap F E c := by sorry
