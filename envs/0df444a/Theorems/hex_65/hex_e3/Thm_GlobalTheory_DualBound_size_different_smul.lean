-- Prove2me | Theorems.hex_65.hex_e3.Thm_GlobalTheory_DualBound_size_different_smul
-- name    : GlobalTheory.DualBound.size_different_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:51:28.396846+00:00
-- url     : https://prove2.me/theorems/65e3eff6-4209-45fe-b580-5b60c0520095
-- title:
--   Dual Bound: size different smul
-- statement:
--   The Dual Bound construction uses the size different smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtLowerBoundInverseDifferent.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtLowerBoundInverseDifferent.lean#L46-L65

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_a4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtLowerBoundInverseDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.DualBound

theorem GlobalTheory.DualBound.size_different_smul {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    {a : ℕ} (X : InfinitePlace K → Matrix (Fin a) (Fin a) ℂ) (hX : ∀ w, IsUnit (X w).det)
    {N : Submodule (𝓞 K) (Fin a → K)} (hN : N.FG) (hN0 : N ≠ ⊥) :
    size (Pi.basisFun K (Fin a)) X (differentIdeal ℤ (𝓞 K) • N) =
      size (Pi.basisFun K (Fin a)) X N * |(discr K : ℝ)| ^ ((1 : ℝ) / (2 * (nPl K : ℝ))) := by sorry
