-- Prove2me | Theorems.hex_7c.hex_f7.Thm_P2M_GlobalTheory_PlaneNormApprox_sigR_inclR__50121255c7c3
-- name    : P2M_GlobalTheory_PlaneNormApprox_sigR_inclR__50121255c7c3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:47.100399+00:00
-- url     : https://prove2.me/theorems/7cf79cae-e98e-5e3f-9114-d7e3dc40596a
-- title:
--   P2 M Global Theory Plane Norm Approx sig R incl R  50121255c7c3: P2 M Global Theory Plane Norm Approx sig R incl R  50121255c7c3
-- statement:
--   The P2 M Global Theory Plane Norm Approx sig R incl R  50121255c7c3 construction uses the P2 M Global Theory Plane Norm Approx sig R incl R  50121255c7c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitNormGramDetRationalApproximation.lean#L20-L21

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (K : Type) [Field K] [Algebra F K]

theorem P2M_GlobalTheory_PlaneNormApprox_sigR_inclR__50121255c7c3 (σ : E →ₐ[F] E) (e : E) : sigR K σ (inclR (F := F) K e) = inclR K (σ e) := by sorry

alias «GlobalTheory».«PlaneNormApprox».«sigR_inclR'» := P2M_GlobalTheory_PlaneNormApprox_sigR_inclR__50121255c7c3
