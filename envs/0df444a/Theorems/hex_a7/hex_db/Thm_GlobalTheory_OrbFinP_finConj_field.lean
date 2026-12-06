-- Prove2me | Theorems.hex_a7.hex_db.Thm_GlobalTheory_OrbFinP_finConj_field
-- name    : GlobalTheory.OrbFinP.finConj_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:12.030095+00:00
-- url     : https://prove2.me/theorems/a7dbe3c7-b81d-5442-964e-a829a79885cc
-- title:
--   Orb Fin P: fin Conj field
-- statement:
--   The Orb Fin P construction uses the fin Conj field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean#L57-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean#L57-L82

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinP

theorem GlobalTheory.OrbFinP.finConj_field {k : Type} [NontriviallyNormedField k] {n : ℕ} (U : Subgroup (GL (Fin n) k))
    (hUo : IsOpen (U : Set (GL (Fin n) k))) (hUc : IsCompact (U : Set (GL (Fin n) k))) (a : GL (Fin n) k)
    (ha : (a : Matrix (Fin n) (Fin n) k).charpoly.Separable) : FinConj U a := by sorry
