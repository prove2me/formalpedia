-- Prove2me | Theorems.hex_5b.hex_17.Thm_GlobalTheory_QuotCoord_toLp_mem_pv
-- name    : GlobalTheory.QuotCoord.toLp_mem_pv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:54.005531+00:00
-- url     : https://prove2.me/theorems/5b17187a-f635-5cd3-bf23-7e8783010bef
-- title:
--   Quot Coord: to Lp mem pv
-- statement:
--   The Quot Coord construction uses the to Lp mem pv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientLatticeRealizedIsometrically.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/QuotientLatticeRealizedIsometrically.lean#L86-L97

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_bc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientLatticeRealizedIsometrically
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.QuotCoord
open QuotientRealization
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {n m : ℕ}

theorem GlobalTheory.QuotCoord.toLp_mem_pv (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
    (A : Submodule (𝓞 K) (Fin n → K)) (w : InfinitePlace K) (u : Fin n → ℂ)
    (hu : u ∈ Submodule.span ℂ (fcoord (Pi.basisFun K (Fin n)) X w '' (A : Set (Fin n → K)))) :
    (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin n)) ∈
      pv (Pi.basisFun K (Fin n)) X (Submodule.span K (A : Set (Fin n → K))) w := by sorry
