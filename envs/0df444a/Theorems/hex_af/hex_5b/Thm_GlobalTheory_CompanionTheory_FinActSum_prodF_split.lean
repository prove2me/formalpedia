-- Prove2me | Theorems.hex_af.hex_5b.Thm_GlobalTheory_CompanionTheory_FinActSum_prodF_split
-- name    : GlobalTheory.CompanionTheory.FinActSum.prodF_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:49:21.274869+00:00
-- url     : https://prove2.me/theorems/af5b9af3-5a51-5249-98ed-655639f947e3
-- title:
--   Fin Act Sum: prod F split
-- statement:
--   The Fin Act Sum construction uses the prod F split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHeckeSum.lean#L62-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RestrictedProductHeckeSum.lean#L62-L90

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_97.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSumFiberDecompositionStatement
import Definitions.hex_29.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictedProductQuotientStatement
import Definitions.hex_44.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinActSum
variable {ι Γ : Type} [Group Γ] {Hl : ι → Type} [∀ i, Group (Hl i)]

theorem GlobalTheory.CompanionTheory.FinActSum.prodF_split {p : ∀ i, Γ →* Hl i} {e : ∀ i, Hl i →* Γ} {V : ∀ i, Subgroup (Hl i)} {f : ∀ i, Hl i → ℂ}
    (hpe : ∀ i m, p i (e i m) = m) (hpe' : ∀ i j m, i ≠ j → p j (e i m) = 1)
    (hfV : ∀ i, ∀ u ∈ V i, ∀ x, f i (x * u) = f i x)
    (hS : ∀ x, ∀ᶠ j in cofinite, p j x ∈ V j) {i : ι} {T : List ι} (hi : i ∉ T) (m : Hl i) (q : Γ) :
    (V i : Set (Hl i)).indicator (1 : Hl i → ℂ) (p i q) * prodF p V f (i :: T) (e i m * q) =
      f i m * prodF p V f T q := by sorry
