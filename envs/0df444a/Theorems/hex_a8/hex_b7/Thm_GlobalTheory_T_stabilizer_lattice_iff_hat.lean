-- Prove2me | Theorems.hex_a8.hex_b7.Thm_GlobalTheory_T_stabilizer_lattice_iff_hat
-- name    : GlobalTheory.T.stabilizer_lattice_iff_hat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:38.529152+00:00
-- url     : https://prove2.me/theorems/a8b7eb40-42f9-5b45-8a59-b90f80ef10ad
-- title:
--   T: stabilizer lattice iff hat
-- statement:
--   The T construction uses the stabilizer lattice iff hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLatticeIffHatStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLatticeIffHatStatement.lean#L9-L12

import Mathlib
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stabilizer_lattice_iff_hat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (L : Set (Fin r → E)) (k : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), IsSA G k →
    (IsKM (IsCMField.complexConj E) G L 1 k ↔ GlobalTheory.Mem.Vol.StabHat (maximalRealSubfield E) L k) := by sorry
