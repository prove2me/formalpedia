-- Prove2me | Theorems.hex_5b.hex_ee.Thm_GlobalTheory_NormSum_MovedLattice_coe_alg
-- name    : GlobalTheory.NormSum.MovedLattice.coe_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:46.393564+00:00
-- url     : https://prove2.me/theorems/5bee19d0-5711-5df8-9b07-9cbb7225bd85
-- title:
--   Moved Lattice: coe alg
-- statement:
--   The Moved Lattice construction uses the coe alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L33-L35

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedLattice

theorem GlobalTheory.NormSum.MovedLattice.coe_alg (D : D7) (c : 𝓞 D.host.K) :
    algebraMap (𝓞 D.host.E) D.host.E (algebraMap (𝓞 D.host.K) (𝓞 D.host.E) c) =
      ((c : D.host.K) : D.host.E) := by sorry
