-- Prove2me | Theorems.hex_80.hex_ba.Thm_GlobalTheory_FinTransl_commute_line_fin
-- name    : GlobalTheory.FinTransl.commute_line_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:07.969061+00:00
-- url     : https://prove2.me/theorems/80baf07a-bae0-5994-8848-33685219e882
-- title:
--   Fin Transl: commute line fin
-- statement:
--   The Fin Transl construction uses the commute line fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFiniteTranslate.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFiniteTranslate.lean#L17-L21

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
open GlobalTheory GlobalTheory.FinTransl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.FinTransl.commute_line_fin {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) (t : ℝ) {y : GAd σ J}
    (hy : y ∈ finPts σ J) : Commute (γ t) y := by sorry
