-- Prove2me | Theorems.hex_49.hex_70.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_par_of
-- name    : PositivityTheory.SiegelWeilFormula.Ldexb.par_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:49.534427+00:00
-- url     : https://prove2.me/theorems/49700e8e-9e76-5e56-a1fe-c16b1e9e39b2
-- title:
--   Ldexb: par of
-- statement:
--   The Ldexb construction uses the par of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L114-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L114-L159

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

theorem PositivityTheory.SiegelWeilFormula.Ldexb.par_of {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) {p : G2 σ Y} (h : ParF b p) :
    ∃ t : GL (Fin n) (AE F E), IsPar p t ∧ t.1.det = (inFrame b p).toBlocks₁₁.det := by sorry
