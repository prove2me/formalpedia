-- Prove2me | Theorems.hex_49.hex_99.Thm_DiscreteGroups_sglob_DzType_regular_mul_nm_ne_one
-- name    : DiscreteGroups.sglob.DzType.regular_mul_nm_ne_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:14:02.089826+00:00
-- url     : https://prove2.me/theorems/4999cfd2-4f50-505b-b03d-0574cf1a06e1
-- title:
--   Dz Type: regular mul nm ne one
-- statement:
--   The Dz Type construction uses the regular mul nm ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalOne.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalOne.lean#L51-L56

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_GalUnitCompat
import Definitions.hex_a1.hex_1e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEig
import Definitions.hex_fa.hex_4d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalInd
import Definitions.hex_f3.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_LpTwistLpTwist
import Definitions.hex_b0.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalChi
import Definitions.hex_10.hex_75.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalUnr
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_35.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.regular_mul_nm_ne_one {g n : ℕ} [Fact g.Prime] (hn : 2 ≤ n) {K : Type} [Field K] [Algebra (ZMod g) K]
    {ξ : Kˣ →* ℂˣ} (hξ : GlobalTheory.Published.IsRegularChar g n ξ) (χ₀ : (ZMod g)ˣ →* ℂˣ) : ξ * nmChar K χ₀ ≠ 1 := by sorry
