-- Prove2me | Theorems.hex_72.hex_40.Thm_P2M_ChowFormHeightComparison__CF_A_mem_minimalPrimes_iff_f390dcd267a4
-- name    : P2M_ChowFormHeightComparison__CF_A_mem_minimalPrimes_iff_f390dcd267a4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:53:36.307651+00:00
-- url     : https://prove2.me/theorems/7240f586-a173-4d3e-9e17-7bd7face8f6e
-- title:
--   P2 M Chow Form Height Comparison  CF A mem minimal Primes iff f390dcd267a4: P2 M Chow Form Height Comparison  CF A mem minimal Primes iff f390dcd267a4
-- statement:
--   The P2 M Chow Form Height Comparison  CF A mem minimal Primes iff f390dcd267a4 construction uses the P2 M Chow Form Height Comparison  CF A mem minimal Primes iff f390dcd267a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L151-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L151-L173

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_mem_minimalPrimes_iff_f390dcd267a4 (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) (u : Fin m → R)
    (q : Ideal A) [hq : q.IsPrime] :
    pr c t q ∈ (pr c t ⊥ ⊔ Ideal.span {linForm u}).minimalPrimes ↔
      q ∈ (Ideal.span {eval₂Hom c t (linForm u)}).minimalPrimes := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«mem_minimalPrimes_iff» := P2M_ChowFormHeightComparison__CF_A_mem_minimalPrimes_iff_f390dcd267a4
