-- Prove2me | Theorems.hex_5e.hex_8f.Thm_GlobalTheory_CompactOpenIntegers_stab_compact_open
-- name    : GlobalTheory.CompactOpenIntegers.stab_compact_open
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:21:04.790585+00:00
-- url     : https://prove2.me/theorems/5e8f1a8e-b7ac-596c-a039-d87a7c5d8d5b
-- title:
--   Compact Open Integers: stab compact open
-- statement:
--   The Compact Open Integers construction uses the stab compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L249-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L249-L304

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {S : Type} [CommRing S] {n : Type} [Fintype n] [DecidableEq n]
variable [TopologicalSpace S] [IsTopologicalRing S] {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompactOpenIntegers.stab_compact_open [T2Space S] {φ : G →* GL n S} (hφ : IsClosedEmbedding φ) {e : S}
    {Λ : Set (n → S)} (hΛ : IsCompact Λ) (ho : IsOpen {y : n → S | e • y ∈ Λ}) (he : ∀ y ∈ Λ, e • y = y)
    (hy : ∀ j, e • Pi.single j (1 : S) ∈ Submodule.span S Λ) {P : Subgroup G}
    (hP : ∀ g, g ∈ P ↔ cut e (φ g).val = (φ g).val) :
    ∃ K ≤ P, IsCompact (K : Set G) ∧ IsOpen (K.subgroupOf P : Set P) ∧
      ∀ g, g ∈ K ↔ g ∈ P ∧ ∀ y : n → S, e • y = y → (y ∈ Λ ↔ (φ g).val *ᵥ y ∈ Λ) := by sorry
