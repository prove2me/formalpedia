-- Prove2me | Theorems.hex_65.hex_2b.Thm_GlobalTheory_DenseCompl_exists_eq_algebraMap_of_valued_le_one
-- name    : GlobalTheory.DenseCompl.exists_eq_algebraMap_of_valued_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:30:12.817611+00:00
-- url     : https://prove2.me/theorems/652b03e1-3157-4f5e-a472-2b89267e35ab
-- title:
--   Dense Compl: exists eq algebra Map of valued le one
-- statement:
--   The Dense Compl construction uses the exists eq algebra Map of valued le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SurjectiveAlgebraMapAdicCompletionCompleteDvr.lean#L8-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SurjectiveAlgebraMapAdicCompletionCompleteDvr.lean#L8-L48

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_dc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SurjectiveAlgebraMapAdicCompletionCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
open GlobalTheory GlobalTheory.DenseCompl

theorem GlobalTheory.DenseCompl.exists_eq_algebraMap_of_valued_le_one {W Qq : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] {π : W}
    (hπ : Irreducible π) (hc : IsAdicComplete (Ideal.span {π}) W) (v : HeightOneSpectrum W)
    {a : v.adicCompletion Qq} (ha : Valued.v a ≤ 1) :
    ∃ L : W, a = algebraMap Qq (v.adicCompletion Qq) (algebraMap W Qq L) := by sorry
