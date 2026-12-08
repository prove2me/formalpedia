-- Prove2me | Theorems.hex_d8.hex_e2.Thm_GlobalTheory_CompanionTheory_IwJac_mk_fiber
-- name    : GlobalTheory.CompanionTheory.IwJac.mk_fiber
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:44:56.463482+00:00
-- url     : https://prove2.me/theorems/d8e21e23-da8a-5a4e-abbd-7a546e17ea96
-- title:
--   Iw Jac: mk fiber
-- statement:
--   The Iw Jac construction uses the mk fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkFiber.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkFiber.lean#L39-L59

import Mathlib
import Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotentStatement
import Definitions.hex_06.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegralStatement
import Definitions.hex_8d.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPowStatement
import Definitions.hex_b7.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSumStatement
import Definitions.hex_b4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkFiber
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac PositivityTheory.Rg.BcB.F.Tail.BS
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwJac.mk_fiber {ϖ : kˣ} (h1 : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) {m m' : GL (Fin n) k}
    (hm : m ∈ nO k n) (hm' : m' ∈ nO k n) :
    (QuotientGroup.mk (m * tor ϖ x) : GL (Fin n) k ⧸ iwahori k (Fin n)) = QuotientGroup.mk (m' * tor ϖ x) ↔
      m⁻¹ * m' ∈ filt ϖ x n := by sorry
