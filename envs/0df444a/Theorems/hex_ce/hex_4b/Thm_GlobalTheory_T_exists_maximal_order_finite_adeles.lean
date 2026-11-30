-- Prove2me | Theorems.hex_ce.hex_4b.Thm_GlobalTheory_T_exists_maximal_order_finite_adeles
-- name    : GlobalTheory.T.exists_maximal_order_finite_adeles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:06:57.978132+00:00
-- url     : https://prove2.me/theorems/ce4bfe16-9a94-57ac-b5e4-8bc7a9e0d293
-- title:
--   T: exists maximal order finite adeles
-- statement:
--   The T construction uses the exists maximal order finite adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalOrderFiniteAdelesStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaximalOrderFiniteAdelesStatement.lean#L11-L15

import Mathlib
import Definitions.hex_58.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdeles
import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdelesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_maximal_order_finite_adeles : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    ∃ (R : Subring (Af F ⊗[F] E)) (ι : (Af F ⊗[F] E) ≃+* FiniteAdeleRing (𝓞 E) E), (∀ y, y ∈ R ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1) ∧
      IsCompact (R : Set (Af F ⊗[F] E)) ∧ IsOpen (R : Set (Af F ⊗[F] E)) ∧ (∀ a ∈ R, sigR (Af F) σ a ∈ R) ∧
      ∀ a : Af F ⊗[F] E, ∃ N : ℕ, N ≠ 0 ∧ (N : Af F ⊗[F] E) * a ∈ R := by sorry
