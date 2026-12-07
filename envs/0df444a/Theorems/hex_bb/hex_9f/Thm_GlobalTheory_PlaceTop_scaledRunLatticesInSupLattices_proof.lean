-- Prove2me | Theorems.hex_bb.hex_9f.Thm_GlobalTheory_PlaceTop_scaledRunLatticesInSupLattices_proof
-- name    : GlobalTheory.PlaceTop.scaledRunLatticesInSupLattices_proof
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:43:58.894211+00:00
-- url     : https://prove2.me/theorems/bb9f8fbc-291f-50ca-b433-82b13342481f
-- title:
--   Place Top: scaled Run Lattices In Sup Lattices proof
-- statement:
--   The Place Top construction uses the scaled Run Lattices In Sup Lattices proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledRunLatticesInSupLatticesProof.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledRunLatticesInSupLatticesProof.lean#L45-L48

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_09.hex_41.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProofStatement
import Definitions.hex_17.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_WeightNormalizerAndExponentsOfWeightSumStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeightStatement
import Definitions.hex_9c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBoundStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledRunLatticesInSupLatticesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
open GlobalTheory GlobalTheory.PlaceTop

theorem GlobalTheory.PlaceTop.scaledRunLatticesInSupLattices_proof : ScaledLatticesInSupLattices := by sorry
