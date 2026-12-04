-- Prove2me | Theorems.hex_c4.hex_49.Thm_GlobalTheory_LocOver_TermLat_lset_of
-- name    : GlobalTheory.LocOver.TermLat.lset_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:37:46.494242+00:00
-- url     : https://prove2.me/theorems/c4490ea4-d3c4-57ca-8f3e-bbd0cd5031bd
-- title:
--   Term Lat: lset of
-- statement:
--   The Term Lat construction uses the lset of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDatumOfTermReadOnLattice.lean#L154-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianDatumOfTermReadOnLattice.lean#L154-L182

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLattices
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)

theorem GlobalTheory.LocOver.TermLat.lset_of (f : Fin (r + 1) → V) (g : Fin (r + 1) → S.V) (gs : Fin r → S.V)
    (hX : ∀ x, x ∈ H.X f ↔ c.e x ∈ S.spanTo g r)
    (hp : ∀ x, x ∈ H.perp (H.X f) ↔ c.e x ∈ perp M.L S.Hm (S.spanTo g r))
    (L : Submodule M.L.O (H.Wb f)) (Λ : Submodule M.L.O V) (n : V ≃ₗ[E] V) (hn : c.grp n ∈ S.Nof g)
    (e : c.lat Λ = c.grp n • S.stdLat g gs (c.inn f L))
    (h3 : ∀ x, x ∈ c.inn f L ↔ ∃ y ∈ S.stdLat g gs (c.inn f L),
      y ∈ perp M.L S.Hm (S.spanTo g r) ∧ y - x ∈ S.spanTo g r) :
    (L : Set (H.Wb f)) = H.Lset Λ f := by sorry
