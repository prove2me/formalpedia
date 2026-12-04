-- Prove2me | Theorems.hex_7e.hex_0a.Thm_GlobalTheory_HalfAverage_map_cA_isoMat_transpose
-- name    : GlobalTheory.HalfAverage.map_cA_isoMat_transpose
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:06:17.460824+00:00
-- url     : https://prove2.me/theorems/7e0a0775-5f0a-5a0d-b27e-b86de82c56ae
-- title:
--   Half Average: map c A iso Mat transpose
-- statement:
--   The Half Average construction uses the map c A iso Mat transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticRestrictionIsotropicPartEqPairing.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticRestrictionIsotropicPartEqPairing.lean#L35-L43

import Mathlib
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_0d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticRestrictionIsotropicPartEqPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfAverage
variable {D : D7}

theorem GlobalTheory.HalfAverage.map_cA_isoMat_transpose (V : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) :
    Matrix.transpose (((adj D C * V.gram).map (incA D)).map (cA D)) = (V.gram * C).map (incA D) := by sorry
