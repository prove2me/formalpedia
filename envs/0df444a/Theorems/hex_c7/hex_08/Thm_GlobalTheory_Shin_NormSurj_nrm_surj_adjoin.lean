-- Prove2me | Theorems.hex_c7.hex_08.Thm_GlobalTheory_Shin_NormSurj_nrm_surj_adjoin
-- name    : GlobalTheory.Shin.NormSurj.nrm_surj_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:57:22.067547+00:00
-- url     : https://prove2.me/theorems/c7083ce5-0785-5fad-af0b-2eaa2483f9da
-- title:
--   Norm Surj: nrm surj adjoin
-- statement:
--   The Norm Surj construction uses the nrm surj adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLatticePrimeScaling.lean#L77-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeLatticePrimeScaling.lean#L77-L149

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

theorem GlobalTheory.Shin.NormSurj.nrm_surj_adjoin : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'),
    (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (γ : GL (Fin n) F), ∃ δ : GL (Fin n) F',
      (δ : Matrix (Fin n) (Fin n) F') ∈
        Algebra.adjoin F' {((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F')} ∧
      nrm s δ = incl F F' n γ := by sorry
