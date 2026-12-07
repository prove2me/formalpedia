-- Prove2me | Theorems.hex_68.hex_d7.Thm_PositivityTheory_SiegelWeilFormula_KK_trace_form_sign_eq
-- name    : PositivityTheory.SiegelWeilFormula.KK.trace_form_sign_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:13:56.939679+00:00
-- url     : https://prove2.me/theorems/68d7223e-7574-5c88-a2cd-7f2ea09b85dc
-- title:
--   KK: trace form sign eq
-- statement:
--   The KK construction uses the trace form sign eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean#L44-L64

import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Matrix
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KK.trace_form_sign_eq {A : Matrix (Fin m) (Fin m) ℂ} {C bw : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {ε : ℤˣ}
    (hJ : bwᵀ * C * bw.map star = jE n ε) (x V : Matrix (Fin m) (Fin n) ℂ) :
    T1 A C bw x V = ((ε : ℤ) : ℂ) * trace (xᵀ * A * V.map star) := by sorry
