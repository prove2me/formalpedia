-- Prove2me | Theorems.hex_b6.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__generic_kills_B_9dc148011f80
-- name    : P2M_Formalism_MainNotions_BridgeLemma__generic_kills_B_9dc148011f80
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:56.089874+00:00
-- url     : https://prove2.me/theorems/b6dc13ea-a4a0-5ab3-964c-73008754efd2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  generic kills B 9dc148011f80: P2 M Formalism Main Notions Bridge Lemma  generic kills B 9dc148011f80
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  generic kills B 9dc148011f80 construction uses the P2 M Formalism Main Notions Bridge Lemma  generic kills B 9dc148011f80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PartnerThetaInclusion.lean#L41-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PartnerThetaInclusion.lean#L41-L91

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

theorem P2M_Formalism_MainNotions_BridgeLemma__generic_kills_B_9dc148011f80 (hg : g ≠ 0) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hc : IsFixedConv Λ g F) (hc' : IsFixedConv Λ g F')
    (hgen : IsGeneric Λ g F F') : ∀ w ∈ BLat Λ F F', (g : 𝓞 E) • w ∈ UU Λ F F' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«generic_kills_B» := P2M_Formalism_MainNotions_BridgeLemma__generic_kills_B_9dc148011f80
