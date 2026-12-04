-- Prove2me | Theorems.hex_9b.hex_38.Thm_GlobalTheory_SymLevelMul_co_of_mem_flagS
-- name    : GlobalTheory.SymLevelMul.co_of_mem_flagS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:16:49.063676+00:00
-- url     : https://prove2.me/theorems/9b3875ba-5d70-5301-a1b8-3620e2da4be4
-- title:
--   Sym Level Mul: co of mem flag S
-- statement:
--   The Sym Level Mul construction uses the co of mem flag S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L172-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L172-L186

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem GlobalTheory.SymLevelMul.co_of_mem_flagS (hq : q ≠ 0) (hP : (q : 𝓞 E) ∈ P.asIdeal) {k₀ rS n c s p : ℕ} (hk : k₀ ≤ n)
    {v : Sp E (n + c)} (hv : v ∈ flagS P q k₀ rS n c s) (hp : p < n + c) (h : bd5 k₀ rS s ≤ symIdx k₀ rS p) :
    IntAt P (co q k₀ n c v p) ∧ redP P (co q k₀ n c v p) = 0 := by sorry
