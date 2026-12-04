-- Prove2me | Theorems.hex_50.hex_9e.Thm_GlobalTheory_UnramDoublingProof_cellLen_eq
-- name    : GlobalTheory.UnramDoublingProof.cellLen_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:53:15.631533+00:00
-- url     : https://prove2.me/theorems/509e417b-f646-561b-8f3c-894d17f0772c
-- title:
--   Unram Doubling Proof: cell Len eq
-- statement:
--   The Unram Doubling Proof construction uses the cell Len eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCommensuratedKO.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsCommensuratedKO.lean#L27-L33

import Mathlib
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasBoundedSumsOne
import Definitions.hex_93.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasSumSphericalFunctionDoublingLengthStatement
import Definitions.hex_7f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalSameDoubleCosetSumsZonalStatement
import Definitions.hex_34.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BiInvariantReplaceSameDoubleCosetSums
import Definitions.hex_dd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightInvariantEqSumOpenSubgroupCosets
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.GLDoubling
open GlobalTheory GlobalTheory.UnramDoublingProof
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.UnramDoublingProof.cellLen_eq {N : ℕ} {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (e : Fin N → ℤ) (he : Antitone e)
    (g : GL (Fin N) k) (hg : g ∈ cell k (Fin N) ϖ e) : cellLen hϖ g = (∑ i, |e i|).toNat := by sorry
