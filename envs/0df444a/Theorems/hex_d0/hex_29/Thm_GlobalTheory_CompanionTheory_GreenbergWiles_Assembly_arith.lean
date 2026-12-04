-- Prove2me | Theorems.hex_d0.hex_29.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_Assembly_arith
-- name    : GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.arith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:45:19.633553+00:00
-- url     : https://prove2.me/theorems/d0291461-b0ed-5fbe-b9ef-93ae321bb659
-- title:
--   Assembly: arith
-- statement:
--   The Assembly construction uses the arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GreenbergWilesOfPoitouTate.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GreenbergWilesOfPoitouTate.lean#L21-L33

import Mathlib
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_46.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelmerGroupDualExactStatement
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDualAll
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesFormulaStatement
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEulerPlaces
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalGlobalDual
import Definitions.hex_fc.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalizationExactStatement
import Definitions.hex_68.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiPerpCondEqAnnihilatorSumPair
import Definitions.hex_18.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveRootOfIsAlgClosure
import Definitions.hex_0b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateShafarevichDualityH1Statement
import Definitions.hex_a4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateEulerCharacteristic
import Definitions.hex_01.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardComapMulCardKerMulCardEq
import Definitions.hex_69.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateNineTermExactStatement
import Definitions.hex_59.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverLStatement
import Definitions.hex_67.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumPerfectApply
import Definitions.hex_72.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesOfPoitouTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GreenbergWiles GlobalTheory.CompanionTheory.GreenbergWiles.Assembly

theorem GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.arith {a s p1 b h1 lam p2 h2 h0' q0 h0 m arch : ℕ}
    (h4 : a * s * p1 = b * h1 * lam) (h5 : s * p2 = h2 * h0') (h6 : p1 = q0 * p2 * m)
    (h7 : h0 * h2 * m = h1 * arch) (hh1 : 0 < h1) :
    a * h0' * q0 * arch = b * h0 * lam := by sorry
