-- Prove2me | Theorems.hex_b9.hex_da.Thm_GlobalTheory_StdPar_isAutOn_mul_finPts
-- name    : GlobalTheory.StdPar.isAutOn_mul_finPts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:32.655485+00:00
-- url     : https://prove2.me/theorems/b9da90d2-ddb5-57af-8907-f20680522b83
-- title:
--   Std Par: is Aut On mul fin Pts
-- statement:
--   The Std Par construction uses the is Aut On mul fin Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFiniteTranslate.lean#L51-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFiniteTranslate.lean#L51-L114

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFiniteTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.IdTorus GlobalTheory.GLTwoHecke
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut (IsMaxCpt)
open GlobalTheory.StdPar
noncomputable section
open GlobalTheory.FinTransl

theorem GlobalTheory.StdPar.isAutOn_mul_finPts : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}, IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ {K : Subgroup (GAd σ J)}, K ≤ infPts σ J → ∀ {T : Finset (Fin r)} {f : GAd σ J → ℂ}, IsAutOn σ J X Y T K f →
      ∀ y ∈ finPts σ J, IsAutOn σ J X Y T K (fun g => f (g * y)) := by sorry
