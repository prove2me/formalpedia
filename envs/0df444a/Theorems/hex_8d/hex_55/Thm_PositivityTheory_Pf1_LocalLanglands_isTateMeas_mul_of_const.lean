-- Prove2me | Theorems.hex_8d.hex_55.Thm_PositivityTheory_Pf1_LocalLanglands_isTateMeas_mul_of_const
-- name    : PositivityTheory.Pf1.LocalLanglands.isTateMeas_mul_of_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:40.996034+00:00
-- url     : https://prove2.me/theorems/8d555008-2a0b-5c4c-b7d1-d028699c1d25
-- title:
--   Local Langlands: is Tate Meas mul of const
-- statement:
--   The Local Langlands construction uses the is Tate Meas mul of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/HasExponentMulOfIsUnram.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/HasExponentMulOfIsUnram.lean#L63-L78

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ} {t : ℝ} {e : ℂ}

theorem PositivityTheory.Pf1.LocalLanglands.isTateMeas_mul_of_const {μ : kˣ →* ℂˣ} (hμ : IsUnram μ) {c : kˣ} {a : ℕ} (hc : HasConductor ψ c)
    (ha : HasExponent χ a) {m : ℂˣ} (hm : ∀ r : kˣ, ord k r = ord k c - a → μ r = m) (he : IsTateMeas ψ t χ e) :
    IsTateMeas ψ t (χ * μ) (((m⁻¹ : ℂˣ) : ℂ) * e) := by sorry
