-- Prove2me | Theorems.hex_76.hex_bd.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_B_eq_bot_1c372cf3a995
-- name    : P2M_Formalism_MainNotions_BridgeLemma__generic_B_eq_bot_1c372cf3a995
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:53.322105+00:00
-- url     : https://prove2.me/theorems/76bd933a-385b-5f6c-8436-48a2a409222e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  generic B eq bot 1c372cf3a995: P2 M Formalism Main Notions Bridge Lemma  generic B eq bot 1c372cf3a995
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  generic B eq bot 1c372cf3a995 construction uses the P2 M Formalism Main Notions Bridge Lemma  generic B eq bot 1c372cf3a995 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PartnerThetaInclusion.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PartnerThetaInclusion.lean#L93-L102

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_48.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleFamilyOfSteps
import Definitions.hex_1d.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfFirstSteps
import Definitions.hex_4b.hex_9b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PartnerThetaInclusion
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}

theorem P2M_Formalism_MainNotions_BridgeLemma__generic_B_eq_bot_1c372cf3a995 (hg : g ≠ 0) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hc : IsFixedConv Λ g F)
    (hc' : IsFixedConv Λ g F') (hgen : IsGeneric Λ g F F') : gB Λ g F F' = ⊥ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«generic_B_eq_bot» := P2M_Formalism_MainNotions_BridgeLemma__generic_B_eq_bot_1c372cf3a995
