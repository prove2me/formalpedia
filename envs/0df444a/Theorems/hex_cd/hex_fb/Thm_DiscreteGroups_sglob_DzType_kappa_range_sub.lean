-- Prove2me | Theorems.hex_cd.hex_fb.Thm_DiscreteGroups_sglob_DzType_kappa_range_sub
-- name    : DiscreteGroups.sglob.DzType.kappa_range_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:49:12.439465+00:00
-- url     : https://prove2.me/theorems/cdfb9700-aa15-5da4-b164-1dce1994db64
-- title:
--   Dz Type: kappa range sub
-- statement:
--   The Dz Type construction uses the kappa range sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalKappa.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalKappa.lean#L17-L26

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal ValuativeRel GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option linter.style.haveILetI false

theorem DiscreteGroups.sglob.DzType.kappa_range_sub {K F : Type} [Field K] [Field F] [DecidableEq F] [Finite K] (f : K →+* F) :
    Set.range f ⊆ ↑((Polynomial.X ^ Nat.card K - Polynomial.X : Polynomial F).roots.toFinset) := by sorry
