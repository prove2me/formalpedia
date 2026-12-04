-- Prove2me | Theorems.hex_7a.hex_90.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ldexb_toCols__eq_fromRows_11a1b62df516
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ldexb_toCols__eq_fromRows_11a1b62df516
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:55:53.431508+00:00
-- url     : https://prove2.me/theorems/7a90c0f3-195b-5f60-b2ba-527e0ad3ed19
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ldexb to Cols  eq from Rows 11a1b62df516: P2 M Positivity Theory Siegel Weil Formula Ldexb to Cols  eq from Rows 11a1b62df516
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ldexb to Cols  eq from Rows 11a1b62df516 construction uses the P2 M Positivity Theory Siegel Weil Formula Ldexb to Cols  eq from Rows 11a1b62df516 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L61-L63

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Ldexb_toCols__eq_fromRows_11a1b62df516 {R m k : Type} (M : Matrix (m ⊕ m) (k ⊕ k) R) :
    M.toCols₁ = Matrix.fromRows M.toBlocks₁₁ M.toBlocks₂₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ldexb».«toCols₁_eq_fromRows» := P2M_PositivityTheory_SiegelWeilFormula_Ldexb_toCols__eq_fromRows_11a1b62df516
