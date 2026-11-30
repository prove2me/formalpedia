-- Prove2me | Theorems.hex_b2.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Crv_FrobEst_frob_estimate
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.FrobEst.frob_estimate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:56.846133+00:00
-- url     : https://prove2.me/theorems/b2d661d7-a3fb-531a-a8f4-cf1c149ffbbf
-- title:
--   Frob Est: frob estimate
-- statement:
--   The Frob Est construction uses the frob estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LieSubDegreeBoundByDual.lean#L22-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LieSubDegreeBoundByDual.lean#L22-L60

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulP
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeMonoInjectiveHomStatement
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
import Definitions.hex_a1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactSubDegreeBoundStatement
import Definitions.hex_57.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilatorStatement
import Definitions.hex_5f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LieSubDegreeBoundByDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.FrobEst

theorem GlobalTheory.CompanionTheory.Ar.Crv.FrobEst.frob_estimate : ∀ (K : Type) [Field K] (C : ACurve K) (p : ℕ) [Fact p.Prime] [CharP K p]
    (O : Type) [CommRing O] [StarRing O] (d : ℕ) (D : ConjData C p O d), 2 < p →
    0 ≤ deg C (dotDual C D.lie) ∧
      ∀ W : Submodule K (Fin d → K),
        ((p : ℤ) - 2) * subDeg C D.lie W ≤ deg C (dotDual C D.lie) := by sorry
