-- Prove2me | Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Eis_Conv_Discr_finite_of_isCompact
-- name    : GlobalTheory.Eis.Conv.Discr.finite_of_isCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:31.118768+00:00
-- url     : https://prove2.me/theorems/7e8c1257-58ff-5ce3-b422-23e29ebd24fa
-- title:
--   Discr: finite of is Compact
-- statement:
--   The Discr construction uses the finite of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactAdelesRationalPointsFiniteEventuallyZero.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactAdelesRationalPointsFiniteEventuallyZero.lean#L17-L31

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactAdelesRationalPointsFiniteEventuallyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.Eis.Conv.Discr
open Filter Topology
variable {A E : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [Field E]
  (ι : E →+* A)

theorem GlobalTheory.Eis.Conv.Discr.finite_of_isCompact (h : ∃ U ∈ 𝓝 (0 : A), ∀ x : E, ι x ∈ U → x = 0) {Ω : Set A}
    (hΩ : IsCompact Ω) : {x : E | ι x ∈ Ω}.Finite := by sorry
