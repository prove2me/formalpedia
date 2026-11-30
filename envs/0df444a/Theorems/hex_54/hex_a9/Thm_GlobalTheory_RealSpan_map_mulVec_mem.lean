-- Prove2me | Theorems.hex_54.hex_a9.Thm_GlobalTheory_RealSpan_map_mulVec_mem
-- name    : GlobalTheory.RealSpan.map_mulVec_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:32:22.677325+00:00
-- url     : https://prove2.me/theorems/54a96ca5-9822-5c6c-a6cd-5c596731142f
-- title:
--   Real Span: map mul Vec mem
-- statement:
--   The Real Span construction uses the map mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplexSpanAtRealPlaceAutPointLatticeProperties.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplexSpanAtRealPlaceAutPointLatticeProperties.lean#L57-L67

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_93.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsMore
import Definitions.hex_cb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticeProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.RealSpan
variable {E A : Type} [Field E] [CommRing A] {n : ℕ}

theorem GlobalTheory.RealSpan.map_mulVec_mem (ι : E →+* A) (Y : Matrix (Fin n) (Fin n) E) (S T : Set (Fin n → E))
    (h : ∀ u ∈ S, Y *ᵥ u ∈ T) (u : Fin n → A)
    (hu : u ∈ Submodule.span A ((fun w : Fin n → E => fun i => ι (w i)) '' S)) :
    Y.map ι *ᵥ u ∈ Submodule.span A ((fun w : Fin n → E => fun i => ι (w i)) '' T) := by sorry
