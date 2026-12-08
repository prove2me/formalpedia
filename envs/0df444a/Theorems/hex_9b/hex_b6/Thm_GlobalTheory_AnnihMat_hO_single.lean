-- Prove2me | Theorems.hex_9b.hex_b6.Thm_GlobalTheory_AnnihMat_hO_single
-- name    : GlobalTheory.AnnihMat.hO_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:25:54.867396+00:00
-- url     : https://prove2.me/theorems/9bb65052-8614-5ad3-9df8-bd674f21add1
-- title:
--   Annih Mat: h O single
-- statement:
--   The Annih Mat construction uses the h O single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompactFiniteComponentsOfAnnihilatorOpenSu.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompactFiniteComponentsOfAnnihilatorOpenSu.lean#L19-L25

import Mathlib
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharAnnihilatorOpenSubgroupFinPartCompact
import Definitions.hex_62.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAnnihilatorOpenSubgroupInBox
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumCommutantPreservesLatticeVacua
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_6b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactFiniteComponentsOfAnnihilatorOpenSu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MixModel GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AnnihMat
variable {D : D7}

theorem GlobalTheory.AnnihMat.hO_single (S T : HSp D) (w : WO S T) (i : Fin T.rank) (j : Fin S.rank) (e : AE D) :
    hO S T w (Matrix.single i j (cA D e)) = e * (gA T ⬝ w ⬝ giA S) i j := by sorry
