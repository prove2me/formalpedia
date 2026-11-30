-- Prove2me | Theorems.hex_69.hex_c4.Thm_GlobalTheory_CompanionTheory_UnitFL_centralizer_comm
-- name    : GlobalTheory.CompanionTheory.UnitFL.centralizer_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:27.249965+00:00
-- url     : https://prove2.me/theorems/69c4974d-ab35-4a40-abb9-5faf6f2c861e
-- title:
--   Unit FL: centralizer comm
-- statement:
--   The Unit FL construction uses the centralizer comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L376-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L376-L386

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem GlobalTheory.CompanionTheory.UnitFL.centralizer_comm (hA1 : A1) {K : Type} [Field K] {n : ℕ} (γ : GL (Fin n) K)
    (hs : (γ : Matrix (Fin n) (Fin n) K).charpoly.Separable) {a b : GL (Fin n) K}
    (ha : a ∈ Subgroup.centralizer {γ}) (hb : b ∈ Subgroup.centralizer {γ}) : a * b = b * a := by sorry
