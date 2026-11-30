-- Prove2me | Theorems.hex_7c.hex_3e.Thm_GlobalTheory_Shin_NormSurj_adjoin_comm
-- name    : GlobalTheory.Shin.NormSurj.adjoin_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:57:18.599219+00:00
-- url     : https://prove2.me/theorems/7c3e972e-a5a3-5f2c-ae10-e8f39aec2d00
-- title:
--   Norm Surj: adjoin comm
-- statement:
--   The Norm Surj construction uses the adjoin comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLatticePrimeScaling.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLatticePrimeScaling.lean#L43-L49

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnitsStatement
import Definitions.hex_a6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLatticePrimeScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NormSurj
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem GlobalTheory.Shin.NormSurj.adjoin_comm {A : Type} [Ring A] [Algebra F' A] (M : A) :
    ∀ x ∈ Algebra.adjoin F' {M}, ∀ y ∈ Algebra.adjoin F' {M}, x * y = y * x := by sorry
