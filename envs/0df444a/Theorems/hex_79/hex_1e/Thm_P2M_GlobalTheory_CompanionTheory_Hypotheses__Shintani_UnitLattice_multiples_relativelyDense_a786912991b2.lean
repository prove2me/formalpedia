-- Prove2me | Theorems.hex_79.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_UnitLattice_multiples_relativelyDense_a786912991b2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_UnitLattice_multiples_relativelyDense_a786912991b2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:09:00.523281+00:00
-- url     : https://prove2.me/theorems/791e59f2-073a-5281-8fec-4d4289862199
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Unit Lattice multiples relatively Dense a786912991b2: P2 M Global Theory Companion Theory Hypotheses  Shintani Unit Lattice multiples relativel
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Unit Lattice multiples relatively Dense a786912991b2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Unit Lattice multiples relatively Dense a786912991b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitLogLatticeBoundedTranslate.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitLogLatticeBoundedTranslate.lean#L10-L36

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_28.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitLogLatticeBoundedTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.UnitLattice

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_UnitLattice_multiples_relativelyDense_a786912991b2 (F : Type) [Field F] [NumberField F] (e : ℕ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : logSpace F, ∃ u : (𝓞 F)ˣ,
      ∀ w, |y w + (e : ℝ) * logEmbedding F (Additive.ofMul u) w| ≤ C := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«UnitLattice».«multiples_relativelyDense» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_UnitLattice_multiples_relativelyDense_a786912991b2
