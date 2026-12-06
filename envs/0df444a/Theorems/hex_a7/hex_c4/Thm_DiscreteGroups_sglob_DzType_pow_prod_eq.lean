-- Prove2me | Theorems.hex_a7.hex_c4.Thm_DiscreteGroups_sglob_DzType_pow_prod_eq
-- name    : DiscreteGroups.sglob.DzType.pow_prod_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:29:10.092665+00:00
-- url     : https://prove2.me/theorems/a7c4ca7e-4270-540a-ace3-817c936a992f
-- title:
--   Dz Type: pow prod eq
-- statement:
--   The Dz Type construction uses the pow prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalEps.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalEps.lean#L21-L26

import Mathlib
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
import Definitions.hex_50.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalEps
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem DiscreteGroups.sglob.DzType.pow_prod_eq {ι : Type*} [Fintype ι] (R : ι → ℕ) (F1 F2 : ι → ℂ) (hF : ∀ j, F1 j ^ R j = F2 j ^ R j) :
    (∏ j, F1 j) ^ (∏ j, R j) = (∏ j, F2 j) ^ (∏ j, R j) := by sorry
