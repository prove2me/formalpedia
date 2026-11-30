-- Prove2me | Theorems.hex_68.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_cover_ca715a538c91
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_cover_ca715a538c91
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:00:14.122093+00:00
-- url     : https://prove2.me/theorems/6846ee2f-b59f-5029-b779-1cecbe8177a9
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub encard cover ca715a538c91: P2 M Formalism Main Notions Bridge Lemma  c3sub encard cover ca715a538c91
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub encard cover ca715a538c91 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub encard cover ca715a538c91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L18-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L18-L54

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_cover_ca715a538c91 {γ ι : Type*} (I : Finset ι) (Qn : ι → Set γ) :
    ∀ Q : Set γ, (Q ⊆ ⋃ n ∈ I, Qn n) → ((Q.encard : ℕ∞) : ℝ≥0∞) ≤ ∑ n ∈ I, (((Qn n).encard : ℕ∞) : ℝ≥0∞) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_encard_cover» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_encard_cover_ca715a538c91
