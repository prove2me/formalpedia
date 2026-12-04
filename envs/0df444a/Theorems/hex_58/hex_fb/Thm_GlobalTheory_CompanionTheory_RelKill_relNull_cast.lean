-- Prove2me | Theorems.hex_58.hex_fb.Thm_GlobalTheory_CompanionTheory_RelKill_relNull_cast
-- name    : GlobalTheory.CompanionTheory.RelKill.relNull_cast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:26.660488+00:00
-- url     : https://prove2.me/theorems/58fb1435-dd9e-5742-8977-6aa5e7db8864
-- title:
--   Rel Kill: rel Null cast
-- statement:
--   The Rel Kill construction uses the rel Null cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelNullCast.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelNullCast.lean#L22-L28

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul
import Definitions.hex_c6.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LamFamily
import Definitions.hex_17.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AppendCons
import Definitions.hex_cd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFinsetInf
import Definitions.hex_78.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupMemRelS
import Definitions.hex_c5.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DCupZero
import Definitions.hex_b0.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelNullCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill

theorem GlobalTheory.CompanionTheory.RelKill.relNull_cast {K : Type} [CommRing K] {Y : Scheme.{0}} (q : Y ⟶ Spec (CommRingCat.of K))
    {Q : ObjectProperty (Thick (smFun Y q))} {a n c c' N N' : ℕ} (hc : 1 + a = c) (hc' : 1 + a = c') (hN : 2 + n = N)
    (hN' : 2 + n = N') (r : CH.Cn (G q 1) 2) (z : CH.Cn (G q a) n)
    (h : RelNull (G q c) Q N (cupC q (a := 1) (a' := a) hc hN r z)) :
    RelNull (G q c') Q N' (cupC q (a := 1) (a' := a) hc' hN' r z) := by sorry
