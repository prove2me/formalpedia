-- Prove2me | Theorems.hex_a6.hex_0c.Thm_GlobalTheory_ShortMoveIso_transport
-- name    : GlobalTheory.ShortMoveIso.transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:52.657496+00:00
-- url     : https://prove2.me/theorems/a60ce308-67b3-5443-ab09-61ed15c89068
-- title:
--   Short Move Iso: transport
-- statement:
--   The Short Move Iso construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MarkedLatticeIsometryDoubleCosetMove.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MarkedLatticeIsometryDoubleCosetMove.lean#L16-L47

import Mathlib
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormPlus
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Theorems.hex_18.hex_b2.Thm_GlobalTheory_MarkCoset_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct
open GlobalTheory.ShortMove
open GlobalTheory GlobalTheory.ShortMoveIso
open scoped Matrix

theorem GlobalTheory.ShortMoveIso.transport {G A : Type} [Group G] [CommRing A] {n : ℕ} (f : G →* GL (Fin n) A)
    (Lh : G → AddSubgroup (Fin n → A)) (hL : ∀ g z, z ∈ Lh g ↔ ∃ y ∈ Lh 1, (f g).1 *ᵥ y = z) (N : ℕ) (δ u k : G)
    (hk : Lh k = Lh 1) :
    (∀ z, z ∈ Lh u ↔ (f δ).1 *ᵥ z ∈ Lh (δ * u * k)) ∧
      ∀ x x' a b, (∃ w ∈ Lh 1, (f k).1 *ᵥ a = b + N • w) → (∃ w ∈ Lh u, x - (f u).1 *ᵥ b = N • w) →
        (∃ w ∈ Lh (δ * u * k), x' - (f (δ * u * k)).1 *ᵥ a = N • w) →
        ∃ w ∈ Lh (δ * u * k), (f δ).1 *ᵥ x - x' = N • w := by sorry
