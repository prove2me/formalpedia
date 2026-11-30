-- Prove2me | Theorems.hex_9b.hex_12.Thm_GlobalTheory_NormSum_MovedTheta_mv_mem_IhE
-- name    : GlobalTheory.NormSum.MovedTheta.mv_mem_IhE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:01:43.855134+00:00
-- url     : https://prove2.me/theorems/9b127414-84fe-5101-b8af-4e9cc0d6e946
-- title:
--   Moved Theta: mv mem Ih E
-- statement:
--   The Moved Theta construction uses the mv mem Ih E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRationalPointOfMemMovedThetaLattice.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRationalPointOfMemMovedThetaLattice.lean#L101-L116

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedTheta
open Matrix GlobalTheory.NormSum.AdLattice
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.NormSum.MovedTheta.mv_mem_IhE {cc : Ideal (𝓞 D.host.K)} {g : GL (Fin N) (AE D)} {g' : GL (Fin N') (AE D)}
    {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (h : Moves D g L) (h' : Moves D g' L') {c : 𝓞 D.host.K} (hc : c ∈ cc)
    {B : Matrix (Fin N') (Fin N) D.host.E} (hB : B ∈ YYl D L L') (i : Fin N') (j : Fin N) :
    mv g g' (((c : D.host.K) : D.host.E) • B) i j ∈ IhE D cc := by sorry
