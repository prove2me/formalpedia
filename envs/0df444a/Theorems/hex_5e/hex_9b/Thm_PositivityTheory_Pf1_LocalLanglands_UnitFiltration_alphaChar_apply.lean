-- Prove2me | Theorems.hex_5e.hex_9b.Thm_PositivityTheory_Pf1_LocalLanglands_UnitFiltration_alphaChar_apply
-- name    : PositivityTheory.Pf1.LocalLanglands.UnitFiltration.alphaChar_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:51.304143+00:00
-- url     : https://prove2.me/theorems/5e9b68b0-6024-52c2-baf3-f7fa1b6f1324
-- title:
--   Unit Filtration: alpha Char apply
-- statement:
--   The Unit Filtration construction uses the alpha Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/IsTateMeasMulHighlyRamified.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/IsTateMeasMulHighlyRamified.lean#L81-L84

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_00.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_IsTateMeasMulHighlyRamified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.UnitFiltration
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Pf1.LocalLanglands.UnitFiltration.alphaChar_apply (α : kˣ →* ℂˣ) {p : kˣ} (hp : valuation k (p : k) < 1) {m : ℕ}
    (hα : ∀ x ∈ unitFilt k m, α x = 1) (hpm : valuation k (p : k) * valuation k (p : k) ≤ uniformizer k ^ m)
    (z : Multiplicative (ballSub p)) :
    alphaChar α hp hα hpm z = (α (onePlus hp (Multiplicative.toAdd z)) : ℂ) := by sorry

attribute [defeq] PositivityTheory.Pf1.LocalLanglands.UnitFiltration.alphaChar_apply
