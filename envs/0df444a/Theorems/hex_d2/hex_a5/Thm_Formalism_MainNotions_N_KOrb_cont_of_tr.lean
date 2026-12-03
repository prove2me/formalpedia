-- Prove2me | Theorems.hex_d2.hex_a5.Thm_Formalism_MainNotions_N_KOrb_cont_of_tr
-- name    : Formalism.MainNotions.N.KOrb.cont_of_tr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:11.245882+00:00
-- url     : https://prove2.me/theorems/d2a51145-39e2-5f8c-b3f8-94bb5f5e3006
-- title:
--   KOrb: cont of tr
-- statement:
--   The KOrb construction uses the cont of tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L368-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L368-L379

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG

theorem Formalism.MainNotions.N.KOrb.cont_of_tr {O : Type} [CommRing O] {LL : Type} [Field LL] [TopologicalSpace LL] (e : FractionRing O ≃+* LL)
    {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G] (ι : G →* Γ)
    (hι : KBKa.IotaHomeo ι) {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [t : TopologicalSpace V]
    (ht : KBKa.TopMatch e V) (c : Γ → V) (hc : Continuous fun g => (show TrV e V from c (ι g))) : Continuous c := by sorry
