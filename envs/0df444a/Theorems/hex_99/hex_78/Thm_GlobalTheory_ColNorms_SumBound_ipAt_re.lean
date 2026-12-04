-- Prove2me | Theorems.hex_99.hex_78.Thm_GlobalTheory_ColNorms_SumBound_ipAt_re
-- name    : GlobalTheory.ColNorms.SumBound.ipAt_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:21:33.421687+00:00
-- url     : https://prove2.me/theorems/9978a06c-40b2-53e3-b4a6-e51e06ad4174
-- title:
--   Sum Bound: ip At re
-- statement:
--   The Sum Bound construction uses the ip At re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAtInvNatSmulSelf.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAtInvNatSmulSelf.lean#L88-L94

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.SumBound
open NumberField IsDedekindDomain
open Formalism.L2.DIV Formalism.L2.Col GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (v : InfinitePlace K)

theorem GlobalTheory.ColNorms.SumBound.ipAt_re (h : S.Ok) (φ ψ : S.D → S.V) :
    (S.ipAt h v φ ψ).re = ∑ c ∈ @Finset.univ _ h.fintypeCl,
      (((S.toCSD h).wt c : ℕ) : ℝ)⁻¹ * (S.pairAt v (φ (S.outSec.rep c)) (ψ (S.outSec.rep c))).re := by sorry
