-- Prove2me | Theorems.hex_78.hex_12.Thm_GlobalTheory_CompanionTheory_ZlScalar_prod_fin_absPow
-- name    : GlobalTheory.CompanionTheory.ZlScalar.prod_fin_absPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:41:21.597528+00:00
-- url     : https://prove2.me/theorems/78124c45-23d6-5943-a2c9-e2d71c3654a4
-- title:
--   Zl Scalar: prod fin abs Pow
-- statement:
--   The Zl Scalar construction uses the prod fin abs Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepCentralCharacter.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepCentralCharacter.lean#L24-L28

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_50.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterTwistAbsPow
import Definitions.hex_88.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicInductionCentralCharacterProd
import Definitions.hex_4b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepCentralCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZlScalar
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ZlScalar.prod_fin_absPow (l : ℕ) (c : ℂ) (u : kˣ) :
    ∏ a : Fin l, (c * ((absPow k ((a : ℕ) : ℂ) u : ℂˣ) : ℂ)) =
      c ^ l * ((absPow k (((l * (l - 1) / 2 : ℕ) : ℂ)) u : ℂˣ) : ℂ) := by sorry
