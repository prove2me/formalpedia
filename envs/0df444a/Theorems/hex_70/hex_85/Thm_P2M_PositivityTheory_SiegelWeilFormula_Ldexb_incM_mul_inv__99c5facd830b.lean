-- Prove2me | Theorems.hex_70.hex_85.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul_inv__99c5facd830b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul_inv__99c5facd830b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:04.606886+00:00
-- url     : https://prove2.me/theorems/70854046-de01-5e34-9cc6-392488bd38c4
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul inv  99c5facd830b: P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul inv  99c5facd830b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul inv  99c5facd830b construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexb inc M mul inv  99c5facd830b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L24-L25

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {Y : Spc F E n}
omit [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul_inv__99c5facd830b {ι : Type} [Fintype ι] [DecidableEq ι] (b : GL ι E) : incM F b.1 * incM F (b⁻¹).1 = 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexb».«incM_mul_inv'» := P2M_PositivityTheory_SiegelWeilFormula_Ldexb_incM_mul_inv__99c5facd830b
