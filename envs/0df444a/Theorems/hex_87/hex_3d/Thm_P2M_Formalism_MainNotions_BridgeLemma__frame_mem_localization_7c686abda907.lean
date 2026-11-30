-- Prove2me | Theorems.hex_87.hex_3d.Thm_P2M_Formalism_MainNotions_BridgeLemma__frame_mem_localization_7c686abda907
-- name    : P2M_Formalism_MainNotions_BridgeLemma__frame_mem_localization_7c686abda907
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:56.950502+00:00
-- url     : https://prove2.me/theorems/873d0ba1-4387-5acb-9b53-67253d665bec
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  frame mem localization 7c686abda907: P2 M Formalism Main Notions Bridge Lemma  frame mem localization 7c686abda907
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  frame mem localization 7c686abda907 construction uses the P2 M Formalism Main Notions Bridge Lemma  frame mem localization 7c686abda907 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PartnerThetaInclusion.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PartnerThetaInclusion.lean#L19-L32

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

theorem P2M_Formalism_MainNotions_BridgeLemma__frame_mem_localization_7c686abda907 (F₁ : LFlag S r T) (UUm : Submodule (𝓞 E) S.V) (hX : XLam Λ F₁ ≤ UUm) (hzm : F₁.fl.z ∈ UUm)
    (hc : IsFixedConv Λ g F₁) (P : HeightOneSpectrum (𝓞 E)) (hP : (g : 𝓞 E) ∈ P.asIdeal) (b : Fin (r + 1)) :
    frame F₁ b ∈ (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal UUm) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«frame_mem_localization» := P2M_Formalism_MainNotions_BridgeLemma__frame_mem_localization_7c686abda907
