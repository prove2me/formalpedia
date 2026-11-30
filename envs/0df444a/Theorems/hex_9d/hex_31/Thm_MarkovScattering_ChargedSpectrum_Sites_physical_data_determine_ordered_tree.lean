-- Prove2me | Theorems.hex_9d.hex_31.Thm_MarkovScattering_ChargedSpectrum_Sites_physical_data_determine_ordered_tree
-- name    : MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_ordered_tree
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:56:44.339833+00:00
-- url     : https://prove2.me/theorems/9d31ae05-7302-505d-b04a-c48a8b094a38
-- title:
--   The signed physical calibration determines every ordered tree current separately
-- statement:
--   In two finite shared-site cubic models with nonnegative masses and equal labelled masses and signed physical calibration readings, every fixed ordered tree has the same current for any internal virtualities and common modal external inputs.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/8dea73f898fb90c3991d351dbeddb240745d3e1a/compatibility/charged-spectrum/OrderedTreeCalibration.lean

import Definitions.hex_56.hex_4c.Def_MarkovScatteringCharged_ChargedSpectrumClosure

open MarkovScattering MarkovScattering.WordPlanarTrees MarkovScattering.ChargedSpectrum.Sites Matrix
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]
variable {P Q : Matrix A A ℂ}

theorem MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_ordered_tree (F : Frame P) (H : Frame Q)
    (offset scale : ℝ) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    {m : ℕ} (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ)
    (tree : Tree m) (i : ℕ) (a : A) :
    SpeciesTree.diagramCurrent
        (F.speciesData offset scale X (fun j => F.synth *ᵥ external j)) tree i a =
      SpeciesTree.diagramCurrent
        (H.speciesData offset scale X (fun j => H.synth *ᵥ external j)) tree i a := by sorry
