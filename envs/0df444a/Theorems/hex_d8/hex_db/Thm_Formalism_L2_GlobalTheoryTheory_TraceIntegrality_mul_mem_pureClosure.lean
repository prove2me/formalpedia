-- Prove2me | Theorems.hex_d8.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mul_mem_pureClosure
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mul_mem_pureClosure
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:33:24.850992+00:00
-- url     : https://prove2.me/theorems/d8dbc064-9d9b-5730-9b10-6f3009005619
-- title:
--   Trace Integrality: mul mem pure Closure
-- statement:
--   The Trace Integrality construction uses the mul mem pure Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L65-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L65-L83

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [CommRing E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mul_mem_pureClosure {R : Type} [CommRing R] [Algebra F R] (S₁ : Subring E) (S₂ : Subring R)
    {m m' : E ⊗[F] R}
    (hm : m ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r})
    (hm' : m' ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r}) :
    m * m' ∈ AddSubgroup.closure {z | ∃ a ∈ S₁, ∃ r ∈ S₂, z = a ⊗ₜ[F] r} := by sorry
