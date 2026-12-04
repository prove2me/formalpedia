-- Prove2me | Theorems.hex_c6.hex_9b.Thm_GlobalTheory_WeylLatDualProof_map_nablaX
-- name    : GlobalTheory.WeylLatDualProof.map_nablaX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:26:13.039857+00:00
-- url     : https://prove2.me/theorems/c69b0a98-05a9-540a-8767-537ebac8883b
-- title:
--   Weyl Lat Dual Proof: map nabla X
-- statement:
--   The Weyl Lat Dual Proof construction uses the map nabla X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IncreasingRowChoicePerColumn.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IncreasingRowChoicePerColumn.lean#L22-L35

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_01.hex_79.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwCauchyBinet
import Definitions.hex_13.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CauchyBinet_WwCauchyBinetMain
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof

theorem GlobalTheory.WeylLatDualProof.map_nablaX {Lt : Type} [Fintype Lt] (K : Type) [CommRing K] (N : ℕ) (nu : Lt → YoungDiagram)
    (hY : ∀ s, (nu s).colLen 0 ≤ N) (J : WeylLatticeDuality.ColChoice N nu) :
    map (Int.castRingHom K) (WeylLatticeDuality.nablaX N nu J) =
      ∏ s, rename (sig N s) (GlobalTheory.WeylMinorDual.colProd K N (nu s) (hY s) (J s)) := by sorry
