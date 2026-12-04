-- Prove2me | Theorems.hex_92.hex_0c.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_fromRows_one_zero_mul
-- name    : PositivityTheory.SiegelWeilFormula.Ldexb.fromRows_one_zero_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:19:09.562728+00:00
-- url     : https://prove2.me/theorems/920c585e-9c37-5122-ad3d-a7a23219dd9d
-- title:
--   Ldexb: from Rows one zero mul
-- statement:
--   The Ldexb construction uses the from Rows one zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/InclusionFromRowsIdentityZero.lean#L65-L67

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

theorem PositivityTheory.SiegelWeilFormula.Ldexb.fromRows_one_zero_mul {R k l : Type} [Semiring R] [Fintype k] [DecidableEq k] (S : Matrix k l R) :
    Matrix.fromRows (1 : Matrix k k R) (0 : Matrix k k R) * S = Matrix.fromRows S (0 : Matrix k l R) := by sorry
