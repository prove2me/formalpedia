-- Prove2me | Theorems.hex_94.hex_0f.Thm_GlobalTheory_IotaDet_datum_equivariant
-- name    : GlobalTheory.IotaDet.datum_equivariant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:42:54.602152+00:00
-- url     : https://prove2.me/theorems/940f17a4-6239-5bf5-9cb9-cef5f0c81d88
-- title:
--   Iota Det: datum equivariant
-- statement:
--   The Iota Det construction uses the datum equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L316-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L316-L365

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.datum_equivariant : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p →
    ∀ (h : ℕ) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (D : GlobalTheory.Sandwich.Datum ε h Λ),
      (∀ a : Λ, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D ∘ₗ
          Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D a).map (algebraMap O C)) =
        Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D a).map (algebraMap O C)) ∘ₗ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D) ∧
      (∀ a : Λ, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D ∘ₗ
          Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D a).map (algebraMap O C)) =
        Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D a).map (algebraMap O C)) ∘ₗ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D) ∧
      (∀ c : ℤ_[p], GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D (algebraMap ℤ_[p] Λ c) =
        GlobalTheory.Sandwich.padicToO p O c • (1 : Matrix (Fin h) (Fin h) O)) ∧
      (∀ c : ℤ_[p], GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D (algebraMap ℤ_[p] Λ c) =
        GlobalTheory.Sandwich.padicToO p O c • (1 : Matrix (Fin h) (Fin h) O)) := by sorry
