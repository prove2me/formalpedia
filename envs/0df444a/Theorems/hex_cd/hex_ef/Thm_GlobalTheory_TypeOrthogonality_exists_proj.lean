-- Prove2me | Theorems.hex_cd.hex_ef.Thm_GlobalTheory_TypeOrthogonality_exists_proj
-- name    : GlobalTheory.TypeOrthogonality.exists_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:11:32.447025+00:00
-- url     : https://prove2.me/theorems/cdef517a-fe5e-5468-a56c-70f356bc01f7
-- title:
--   Type Orthogonality: exists proj
-- statement:
--   The Type Orthogonality construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L11-L47

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate

theorem GlobalTheory.TypeOrthogonality.exists_proj {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (hherm : ∀ x ∈ S, ∀ y ∈ S, B x y = starRingEnd ℂ (B y x))
    (hpos : ∀ x ∈ S, x ≠ 0 → 0 < (B x x).re) (u : V) :
    ∃ p ∈ S, ∀ w ∈ S, B (u - p) w = 0 := by sorry
