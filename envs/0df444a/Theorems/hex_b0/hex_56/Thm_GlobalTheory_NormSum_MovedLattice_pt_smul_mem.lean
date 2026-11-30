-- Prove2me | Theorems.hex_b0.hex_56.Thm_GlobalTheory_NormSum_MovedLattice_pt_smul_mem
-- name    : GlobalTheory.NormSum.MovedLattice.pt_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:01:39.114238+00:00
-- url     : https://prove2.me/theorems/b056cb7a-2d50-5bf7-af9f-ab3343555df8
-- title:
--   Moved Lattice: pt smul mem
-- statement:
--   The Moved Lattice construction uses the pt smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaLatticePointMemThetaLatticeOfAdelic.lean#L88-L112

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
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

theorem GlobalTheory.NormSum.MovedLattice.pt_smul_mem (D : D7) (hD : GL3Theta.InducedCMType D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}
    (L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    {m : D.host.E} (hm : m ∈ ext D cc) {y : Matrix (Fin N') (Fin N) D.host.E} (hy : y ∈ YYl D L₁ L₁') :
    pt D (tor0 D cc δ) δ (m • y) ∈ La D (tor0 D cc δ) L₁ L₁' := by sorry
