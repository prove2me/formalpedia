-- Prove2me | Theorems.hex_bc.hex_a4.Thm_UpperTheory_TNZ_Grp_JacquetKernel_eventually_mem_twKer_NO
-- name    : UpperTheory.TNZ.Grp.JacquetKernel.eventually_mem_twKer_NO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:38:01.541189+00:00
-- url     : https://prove2.me/theorems/bca4c2ea-ffb1-5a6b-b9af-2f12249ee1d0
-- title:
--   Jacquet Kernel: eventually mem tw Ker NO
-- statement:
--   The Jacquet Kernel construction uses the eventually mem tw Ker NO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetKernel.lean#L123-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetKernel.lean#L123-L145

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

theorem UpperTheory.TNZ.Grp.JacquetKernel.eventually_mem_twKer_NO {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V) {ϖ : kˣ} (hϖ : IsUnif ϖ) {x : V}
    (hx : x ∈ twKer π (unipRad k G.e) 1) :
    ∀ᶠ m : ℕ in Filter.atTop, π (G.zEl ϖ ^ m) x ∈ twKer π G.NO 1 := by sorry
