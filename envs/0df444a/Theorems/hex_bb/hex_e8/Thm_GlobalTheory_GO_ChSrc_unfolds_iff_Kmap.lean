-- Prove2me | Theorems.hex_bb.hex_e8.Thm_GlobalTheory_GO_ChSrc_unfolds_iff_Kmap
-- name    : GlobalTheory.GO.ChSrc.unfolds_iff_Kmap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:34.766336+00:00
-- url     : https://prove2.me/theorems/bbe82338-3a70-59f5-9c5b-8db3f0d570c4
-- title:
--   Ch Src: unfolds iff Kmap
-- statement:
--   The Ch Src construction uses the unfolds iff Kmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L549-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L549-L558

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)

theorem GlobalTheory.GO.ChSrc.unfolds_iff_Kmap (hc : X.Tau → HCParam R) (U : A.UnfFam σ) : A.Unfolds σ hc U ↔
    ∀ i, i < R.m → ∀ c c' x, (A.chainWith σ hc U).Kmap i c c' (A.ev σ i x) = A.ev σ (i + 1) (A.ker i c c' x) := by sorry
