-- Prove2me | Theorems.hex_97.hex_b7.Thm_GlobalTheory_ResLineLevi_levi_dec_line
-- name    : GlobalTheory.ResLineLevi.levi_dec_line
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:26:13.410184+00:00
-- url     : https://prove2.me/theorems/97b78706-858d-5f1b-9f6b-407acdb934b0
-- title:
--   Res Line Levi: levi dec line
-- statement:
--   The Res Line Levi construction uses the levi dec line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFrameStabOfParFlag.lean#L55-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemFrameStabOfParFlag.lean#L55-L88

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlag
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFrameStabOfParFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ResLineLevi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ResLineLevi.levi_dec_line : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ p l, Scales σ J (col X) p l → ∃ u ∈ unipRad σ J (col X), ∃ m ∈ levi σ J X Y {0}, p = u * m ∧ Scales σ J (col X) m l ∧ (p ∈ ratPts σ J → m ∈ ratPts σ J) ∧ (absE F E l = 1 → m ∈ leviOne σ J X Y {0}) := by sorry
