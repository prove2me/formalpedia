-- Prove2me | Theorems.hex_76.hex_db.Thm_GlobalTheory_CompanionTheory_FcSmooth_WordBd_pow_apply
-- name    : GlobalTheory.CompanionTheory.FcSmooth.WordBd.pow_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:12.270882+00:00
-- url     : https://prove2.me/theorems/76db5ce1-309f-5382-90f8-d7a5095d62b2
-- title:
--   Word Bd: pow apply
-- statement:
--   The Word Bd construction uses the pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordLaplacianPowerBound.lean#L187-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightWordLaplacianPowerBound.lean#L187-L193

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_95.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevIntegrationByParts
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionNormBound
import Definitions.hex_54.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordLaplacianPowerBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_b9.Thm_GlobalTheory_CompanionTheory_CurveJ_sob_comb
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_CompanionTheory_SecBd_cls_congr
import Theorems.hex_32.hex_83.Thm_GlobalTheory_CompanionTheory_SecBd_cls_eq
import Theorems.hex_b7.hex_46.Thm_GlobalTheory_CompanionTheory_SecBd_cls_sub
import Theorems.hex_f7.hex_dc.Thm_GlobalTheory_CompanionTheory_SecBd_cls_sum
import Theorems.hex_5d.hex_ed.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_bs
import Theorems.hex_5b.hex_50.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_congr
import Theorems.hex_b7.hex_6b.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_smul
import Theorems.hex_50.hex_de.Thm_GlobalTheory_CompanionTheory_SobOpsPf_sob_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcSmooth GlobalTheory.CompanionTheory.FcSmooth.WordBd
open GlobalTheory.CompanionTheory.CurveJ (sob_comb)
open GlobalTheory.CompanionTheory.SobOpsPf (sob_bs sob_congr sob_smul sob_sum)
open GlobalTheory.CompanionTheory.SecBd (cls_sum cls_congr cls_eq cls_sub)
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.FcSmooth.WordBd.pow_apply (hu : Uniq μ V) (j : ℕ) {f : Mat n → V} (hf : Sob μ f) :
    (((-∑ i, X hu i * X hu i) ^ j) ⟨cls μ f, cls_mem hf⟩ : Msob μ V).1 = cls μ (Lap^[j] f) := by sorry
