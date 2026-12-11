-- Prove2me | Theorems.hex_80.hex_0b.Thm_GlobalTheory_FrameAut_VecProj_rep_smooth
-- name    : GlobalTheory.FrameAut.VecProj.rep_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:06:14.67451+00:00
-- url     : https://prove2.me/theorems/800bfafa-2611-5534-b9bf-51ccfa654018
-- title:
--   Vec Proj: rep smooth
-- statement:
--   The Vec Proj construction uses the rep smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepDualPairing.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepDualPairing.lean#L111-L117

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_88.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleEquivariantProjection
import Definitions.hex_d5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteUnitaryFinitePointsExistsOpenCompactStatement
import Definitions.hex_d4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalVectorValuedDefiniteUnitaryFormStatement
import Definitions.hex_9a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutRepUSpanValues
import Definitions.hex_88.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairing
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.FrameAut GlobalTheory.FrameAut.VecProj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

theorem GlobalTheory.FrameAut.VecProj.rep_smooth (ρ : Representation ℂ (infU E n) S) (f : forms ρ) :
    IsOpen {k : finU E n | rep ρ k f = f} := by sorry
