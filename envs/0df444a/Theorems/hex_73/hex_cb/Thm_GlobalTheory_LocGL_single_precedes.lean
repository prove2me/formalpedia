-- Prove2me | Theorems.hex_73.hex_cb.Thm_GlobalTheory_LocGL_single_precedes
-- name    : GlobalTheory.LocGL.single_precedes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:46:40.472964+00:00
-- url     : https://prove2.me/theorems/73cb2f13-2fdc-5864-bbfd-7872c8c62016
-- title:
--   Loc GL: single precedes
-- statement:
--   The Loc GL construction uses the single precedes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivMultiProdOne.lean#L840-L873
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivMultiProdOne.lean#L840-L873

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N h : ℕ}

theorem GlobalTheory.LocGL.single_precedes (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    (Segment.single _ (IrrGL.isCusp_ofChar χ hχ)).Precedes (.single _ ((IrrGL.isCusp_ofChar χ hχ).nu 1)) ∧
      ¬ (Segment.single _ ((IrrGL.isCusp_ofChar χ hχ).nu 1)).Precedes (.single _ (IrrGL.isCusp_ofChar χ hχ)) := by sorry
