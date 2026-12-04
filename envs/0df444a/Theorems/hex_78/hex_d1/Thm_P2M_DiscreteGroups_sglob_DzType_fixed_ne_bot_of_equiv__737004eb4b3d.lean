-- Prove2me | Theorems.hex_78.hex_d1.Thm_P2M_DiscreteGroups_sglob_DzType_fixed_ne_bot_of_equiv__737004eb4b3d
-- name    : P2M_DiscreteGroups_sglob_DzType_fixed_ne_bot_of_equiv__737004eb4b3d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:50.862494+00:00
-- url     : https://prove2.me/theorems/78d118c8-8698-5946-86f4-10bb40e2ff41
-- title:
--   P2 M Discrete Groups sglob Dz Type fixed ne bot of equiv  737004eb4b3d: P2 M Discrete Groups sglob Dz Type fixed ne bot of equiv  737004eb4b3d
-- statement:
--   The P2 M Discrete Groups sglob Dz Type fixed ne bot of equiv  737004eb4b3d construction uses the P2 M Discrete Groups sglob Dz Type fixed ne bot of equiv  737004eb4b3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/FixedNeBotOfEquiv.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/FixedNeBotOfEquiv.lean#L16-L23

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_94.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenA
import Definitions.hex_31.hex_8b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsCellFunctional
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_b1.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_FixedNeBotOfEquiv
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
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
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_DiscreteGroups_sglob_DzType_fixed_ne_bot_of_equiv__737004eb4b3d {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {π : Representation ℂ G V} {σ : Representation ℂ G W} (φ : π.Equiv σ) {K : Subgroup G}
    (hπ : fixed π K ≠ ⊥) : fixed σ K ≠ ⊥ := by sorry

alias «DiscreteGroups».«sglob».«DzType».«fixed_ne_bot_of_equiv'» := P2M_DiscreteGroups_sglob_DzType_fixed_ne_bot_of_equiv__737004eb4b3d
