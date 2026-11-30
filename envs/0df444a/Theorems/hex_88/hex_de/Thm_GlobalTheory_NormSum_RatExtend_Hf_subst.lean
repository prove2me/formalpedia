-- Prove2me | Theorems.hex_88.hex_de.Thm_GlobalTheory_NormSum_RatExtend_Hf_subst
-- name    : GlobalTheory.NormSum.RatExtend.Hf_subst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:01:39.350571+00:00
-- url     : https://prove2.me/theorems/88de10a9-b405-53b8-bd51-803c2caefa5e
-- title:
--   Rat Extend: Hf subst
-- statement:
--   The Rat Extend construction uses the Hf subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OmEqPullOfVacuum.lean#L161-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OmEqPullOfVacuum.lean#L161-L172

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RatExtend
variable {D : D7}

theorem GlobalTheory.NormSum.RatExtend.Hf_subst {T : Tor D} {N N' : ℕ} {u : D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ}
    {u' : D.what₂.Tau → Matrix (Fin N') (Fin N') ℂ} (hu : ∀ τ, u τ * (u τ).conjTranspose = 1)
    (hu' : ∀ τ, u' τ * (u' τ).conjTranspose = 1) (z w : VC D N N') :
    Hf D T (subst u u' z) (subst u u' w) = Hf D T z w := by sorry
