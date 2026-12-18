-- Prove2me | Theorems.hex_86.hex_95.Thm_P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_sum_2e63e25da02a
-- name    : P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_sum_2e63e25da02a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:57:10.095197+00:00
-- url     : https://prove2.me/theorems/86957e1d-a606-58a2-8ad3-d62202f516ae
-- title:
--   P2 M Upper Theory TNZ Grp Iwahori  in Pow sum 2e63e25da02a: P2 M Upper Theory TNZ Grp Iwahori  in Pow sum 2e63e25da02a
-- statement:
--   The P2 M Upper Theory TNZ Grp Iwahori  in Pow sum 2e63e25da02a construction uses the P2 M Upper Theory TNZ Grp Iwahori  in Pow sum 2e63e25da02a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Iwahori₂.lean#L33-L39

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_d2.hex_a8.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Iwahori__07b01d2cb6de9524
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
open UpperTheory.TNZ.Grp.Iwahori₂

theorem P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_sum_2e63e25da02a {a : ℕ} {ι : Type} (s : Finset ι) (f : ι → k) (h : ∀ i ∈ s, InPow a (f i)) :
    InPow a (∑ i ∈ s, f i) := by sorry

alias «UpperTheory».«TNZ».«Grp».«Iwahori₂».«inPow_sum» := P2M_UpperTheory_TNZ_Grp_Iwahori__inPow_sum_2e63e25da02a
