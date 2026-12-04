-- Prove2me | Theorems.hex_75.hex_85.Thm_GlobalTheory_LeafCompare_block
-- name    : GlobalTheory.LeafCompare.block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:29:32.549524+00:00
-- url     : https://prove2.me/theorems/75856e9e-ecca-507d-acbc-357726975809
-- title:
--   Leaf Compare: block
-- statement:
--   The Leaf Compare construction uses the block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConjCmHostRootNeSelf.lean#L107-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConjCmHostRootNeSelf.lean#L107-L136

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d7.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LongGeneratorWeights
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block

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
open GlobalTheory GlobalTheory.LeafCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.LongGeneratorWeights
variable {D : D7}

theorem GlobalTheory.LeafCompare.block {p : ℕ} (a l : Fin p → ℕ) (Dm T r c : ℕ) (h40 : 40 * (Dm + 2) ≤ T) (hc : c ≤ T)
    (hgap : ∀ i : Fin p, i.1 + 1 < p → (((T + Dm + 2) * ((T + Dm + 2) + 2 * r) : ℕ) : ℤ) ≤ gapZ a i + 2)
    (hlast : ∀ i : Fin p, i.1 + 1 = p → 2 * T ^ 2 ≤ a i)
    (hL : ∀ i, gapZ l i = if i.1 + 1 < p then Int.fdiv (gapZ a i - (-2)) ((T + Dm + 2 : ℕ) : ℤ)
      else Int.fdiv ((a i : ℤ) - c) ((T + Dm + 2 : ℕ) : ℤ)) :
    Antitone (fun i => ((T : ℤ) + Dm + 4) * l i - a i) ∧ ∀ i, 0 ≤ ((T : ℤ) + Dm + 4) * l i - a i := by sorry
