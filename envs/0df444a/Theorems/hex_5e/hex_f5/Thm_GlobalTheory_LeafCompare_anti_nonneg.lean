-- Prove2me | Theorems.hex_5e.hex_f5.Thm_GlobalTheory_LeafCompare_anti_nonneg
-- name    : GlobalTheory.LeafCompare.anti_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:29:09.921168+00:00
-- url     : https://prove2.me/theorems/5ef5eeb3-473b-542c-be02-e94fe8633962
-- title:
--   Leaf Compare: anti nonneg
-- statement:
--   The Leaf Compare construction uses the anti nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConjCmHostRootNeSelf.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConjCmHostRootNeSelf.lean#L89-L95

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d7.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LongGeneratorWeights
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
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

theorem GlobalTheory.LeafCompare.anti_nonneg {p : ℕ} (g : Fin p → ℤ) (h1 : ∀ (i : Fin p) (h : i.1 + 1 < p), g ⟨i.1 + 1, h⟩ ≤ g i)
    (h2 : ∀ i : Fin p, i.1 + 1 = p → 0 ≤ g i) : Antitone g ∧ ∀ i, 0 ≤ g i := by sorry
