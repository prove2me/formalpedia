-- Prove2me | Theorems.hex_5a.hex_40.Thm_GlobalTheory_T_height_bounded_of_bounded_entries
-- name    : GlobalTheory.T.height_bounded_of_bounded_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:33:56.480974+00:00
-- url     : https://prove2.me/theorems/5a406009-1cbb-54da-a467-0ab69fb79074
-- title:
--   T: height bounded of bounded entries
-- statement:
--   The T construction uses the height bounded of bounded entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntriesStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightBoundedOfBoundedEntriesStatement.lean#L9-L13

import Mathlib
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_3f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_bounded_of_bounded_entries : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (ι : Type) (g : ι → GL (Fin n) (AE F E)),
    (∀ i j, (fun t => (g t : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    (∀ i j, (fun t => (((g t)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j) ∈ Bdd F E ι) →
    ∃ K : ℝ≥0, ∀ t, heightGL F (g t) ≤ K := by sorry
