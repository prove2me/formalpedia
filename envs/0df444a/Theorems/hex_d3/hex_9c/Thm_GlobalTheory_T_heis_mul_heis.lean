-- Prove2me | Theorems.hex_d3.hex_9c.Thm_GlobalTheory_T_heis_mul_heis
-- name    : GlobalTheory.T.heis_mul_heis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:30:45.39649+00:00
-- url     : https://prove2.me/theorems/d39c1da8-4d82-5f37-980a-84f2344c06ec
-- title:
--   T: heis mul heis
-- statement:
--   The T construction uses the heis mul heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisMulHeisStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisMulHeisStatement.lean#L9-L11

import Mathlib
import Definitions.hex_39.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeis
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeisStatement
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

theorem GlobalTheory.T.heis_mul_heis : ∀ (R : Type) [CommRing R] (m : ℕ) (a w a' w' : Fin m → R) (α α' : R),
    Heisenberg₂ a w α * Heisenberg₂ a' w' α' = Heisenberg₂ (a + a') (w + w') (α + α' + ∑ k, a k * w' k) := by sorry
