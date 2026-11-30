-- Prove2me | Theorems.hex_5b.hex_96.Thm_P2M_GlobalTheory_SgInf_BesselExt_continuous_lmulM__8e8d7e801b2f
-- name    : P2M_GlobalTheory_SgInf_BesselExt_continuous_lmulM__8e8d7e801b2f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:37.390884+00:00
-- url     : https://prove2.me/theorems/5b96a39e-63f5-5eaf-91ba-4bdd0d6952af
-- title:
--   P2 M Global Theory Sg Inf Bessel Ext continuous lmul M  8e8d7e801b2f: P2 M Global Theory Sg Inf Bessel Ext continuous lmul M  8e8d7e801b2f
-- statement:
--   The P2 M Global Theory Sg Inf Bessel Ext continuous lmul M  8e8d7e801b2f construction uses the P2 M Global Theory Sg Inf Bessel Ext continuous lmul M  8e8d7e801b2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselMatrixCoeffExtendsBoundedEquivariant.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselMatrixCoeffExtendsBoundedEquivariant.lean#L57-L58

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_2e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnimodularBesselModelUnitaryGroupStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_cb.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendAeLinearOfLocalSqBoundDenseStatement
import Definitions.hex_f8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AeEqOfDenseOfLocalSqBoundStatement
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBesselCoefficientCompactLeStatement
import Definitions.hex_1c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMatrixCoeffExtendsBoundedEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BesselExt
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp]
  {σ : Mat k r → (H →L[ℂ] H)} {w : H} {a : ℝ} {μG : Measure (Mt k r)} {d : ℝ}
  {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {π : Mat k r → (Wp →L[ℂ] Wp)} {μS : Measure (Mt k r)}

theorem P2M_GlobalTheory_SgInf_BesselExt_continuous_lmulM__8e8d7e801b2f (s : Mat k r) : Continuous (lmulM s : Mt k r → Mt k r) := by sorry

alias «GlobalTheory».«SgInf».«BesselExt».«continuous_lmulM'» := P2M_GlobalTheory_SgInf_BesselExt_continuous_lmulM__8e8d7e801b2f
