-- Prove2me | Theorems.hex_84.hex_15.Thm_GlobalTheory_CompanionTheory_TopGroup_inter_conj_isOpen
-- name    : GlobalTheory.CompanionTheory.TopGroup.inter_conj_isOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:38:22.512462+00:00
-- url     : https://prove2.me/theorems/84150878-0c83-52cc-81ea-61ed2c4e59d6
-- title:
--   Top Group: inter conj is Open
-- statement:
--   The Top Group construction uses the inter conj is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterConjIsOpen.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterConjIsOpen.lean#L8-L26

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_67.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterConjIsOpen
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopGroup

theorem GlobalTheory.CompanionTheory.TopGroup.inter_conj_isOpen :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G),
      IsOpen (J : Set G) → ∀ g : G,
        IsOpen ((J ⊓ J.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by sorry
