-- Prove2me | Theorems.hex_b1.hex_09.Thm_GlobalTheory_DefClassFin_psiAway_psiAway_inv
-- name    : GlobalTheory.DefClassFin.psiAway_psiAway_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:13:00.620194+00:00
-- url     : https://prove2.me/theorems/b109e333-bec6-569b-9097-9dbb51cb5c8b
-- title:
--   Def Class Fin: psi Away psi Away inv
-- statement:
--   The Def Class Fin construction uses the psi Away psi Away inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetDefiniteHermitianFormLevel.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDoubleCosetDefiniteHermitianFormLevel.lean#L75-L78

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_30.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultLabelRank
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionModuleStructure
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelFiniteClassNumberCentraliserTorusStatement
import Definitions.hex_39.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinatesStatement
import Definitions.hex_c5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteHolds
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.DefClassFin
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.DefClassFin.psiAway_psiAway_inv (G : HTGroup p) (x : (AfP p ⊗[ℚ] G.C)ˣ)
    (w : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ) : psiAway G x (psiAway G x⁻¹ w) = w := by sorry
