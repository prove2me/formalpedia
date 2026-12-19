-- Prove2me | Theorems.hex_8a.hex_7b.Thm_UpperTheory_TNZ_Grp_JacquetKernel_eventually_conj_mem_NO
-- name    : UpperTheory.TNZ.Grp.JacquetKernel.eventually_conj_mem_NO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:32:32.223678+00:00
-- url     : https://prove2.me/theorems/8a7b1437-71b0-58c5-918d-aa1b892c81b3
-- title:
--   Jacquet Kernel: eventually conj mem NO
-- statement:
--   The Jacquet Kernel construction uses the eventually conj mem NO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetKernel.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetKernel.lean#L107-L115

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.JacquetKernel.eventually_conj_mem_NO {ϖ : kˣ} (hϖ : IsUnif ϖ) {u : GL (Fin n) k} (hu : u ∈ unipRad k G.e) :
    ∀ᶠ m : ℕ in Filter.atTop, G.zEl ϖ ^ m * u * (G.zEl ϖ ^ m)⁻¹ ∈ G.NO := by sorry
