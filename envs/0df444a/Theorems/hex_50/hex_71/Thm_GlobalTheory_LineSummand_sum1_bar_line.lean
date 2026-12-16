-- Prove2me | Theorems.hex_50.hex_71.Thm_GlobalTheory_LineSummand_sum1_bar_line
-- name    : GlobalTheory.LineSummand.sum1_bar_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:17.505487+00:00
-- url     : https://prove2.me/theorems/50717804-e30a-5a7b-abba-93de33ffcd92
-- title:
--   Line Summand: sum1 bar line
-- statement:
--   The Line Summand construction uses the sum1 bar line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TmulEqZeroOfMemSmulTop.lean#L205-L213

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand

theorem GlobalTheory.LineSummand.sum1_bar_line : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p) (l : ct.Sum1),
  ∃ (M' : Submodule ct.kbar ct.LaBar) (n₀ : ct.LaBar), IsCompl l.bar M' ∧
    (∀ a, ∀ x ∈ l.bar, (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a x ∈ l.bar) ∧ (∀ a, ∀ x ∈ M', (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a x ∈ M') ∧
    l.bar = Submodule.span ct.kbar (Set.range fun a => (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a n₀) ∧
    ∀ t : ct.kbar ⊗[ℤ] 𝓞 D.host.E, tensorAction (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) t n₀ = 0 → t = 0 := by sorry
