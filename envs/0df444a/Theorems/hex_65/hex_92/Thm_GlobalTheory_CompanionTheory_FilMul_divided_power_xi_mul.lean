-- Prove2me | Theorems.hex_65.hex_92.Thm_GlobalTheory_CompanionTheory_FilMul_divided_power_xi_mul
-- name    : GlobalTheory.CompanionTheory.FilMul.divided_power_xi_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:48:07.940769+00:00
-- url     : https://prove2.me/theorems/6592b9bf-f8dd-5d71-98a8-d16ab3be9f7d
-- title:
--   Fil Mul: divided power xi mul
-- statement:
--   The Fil Mul construction uses the divided power xi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineFiltrationMultiplicative.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrystallineFiltrationMultiplicative.lean#L27-L45

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_f8.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FilMul
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem GlobalTheory.CompanionTheory.FilMul.divided_power_xi_mul (i j : ℕ) :
    A.dxi0 i * A.dxi0 j = ((i + j).choose i : A.Acr0) * A.dxi0 (i + j) := by sorry
