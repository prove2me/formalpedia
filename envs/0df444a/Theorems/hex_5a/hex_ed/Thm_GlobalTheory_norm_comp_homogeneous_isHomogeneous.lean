-- Prove2me | Theorems.hex_5a.hex_ed.Thm_GlobalTheory_norm_comp_homogeneous_isHomogeneous
-- name    : GlobalTheory.norm_comp_homogeneous_isHomogeneous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:48.132109+00:00
-- url     : https://prove2.me/theorems/5aed38c9-9d48-5dcd-821c-0afd287a7728
-- title:
--   Global Theory: norm comp homogeneous is Homogeneous
-- statement:
--   The Global Theory construction uses the norm comp homogeneous is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompHomogeneousIsHomogeneous.lean#L8-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormCompHomogeneousIsHomogeneous.lean#L8-L68

import Mathlib
import Definitions.hex_9c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCompHomogeneousIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open MvPolynomial

theorem GlobalTheory.norm_comp_homogeneous_isHomogeneous :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (n d : ℕ)
      (f : MvPolynomial (Fin n) L), f.IsHomogeneous d →
      ∃ F : MvPolynomial (Fin n × Fin (Module.finrank K L)) K,
        F.IsHomogeneous (d * Module.finrank K L) ∧
        ∀ y : Fin n × Fin (Module.finrank K L) → K, MvPolynomial.eval y F =
          Algebra.norm K (MvPolynomial.eval
            (fun i => ∑ j, algebraMap K L (y (i, j)) * Module.finBasis K L j) f) := by sorry
