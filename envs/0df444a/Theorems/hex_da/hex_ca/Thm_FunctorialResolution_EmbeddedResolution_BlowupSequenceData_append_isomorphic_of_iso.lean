-- Prove2me | Theorems.hex_da.hex_ca.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_append_isomorphic_of_iso
-- name    : FunctorialResolution.EmbeddedResolution.BlowupSequenceData.append_isomorphic_of_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:53:56.406623+00:00
-- url     : https://prove2.me/theorems/dacab415-d64e-5c79-872d-f80a7a32e468
-- title:
--   Blowup Sequence Data: append isomorphic of iso
-- statement:
--   The Blowup Sequence Data construction uses the append isomorphic of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/AppendIsomorphism.lean#L76-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/AppendIsomorphism.lean#L76-L136

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_4c.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_ConcatComparisonMap
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_cb.hex_74.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_AppendIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.BlowupSequenceData

theorem FunctorialResolution.EmbeddedResolution.BlowupSequenceData.append_isomorphic_of_iso {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (hzero : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (hmap : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (hcenter : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.append t₁).toSequenceOfBlowups.Isomorphic (s.append t₂).toSequenceOfBlowups := by sorry
