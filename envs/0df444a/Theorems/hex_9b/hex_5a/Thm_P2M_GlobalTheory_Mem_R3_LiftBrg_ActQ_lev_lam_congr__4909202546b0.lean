-- Prove2me | Theorems.hex_9b.hex_5a.Thm_P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_lev_lam_congr__4909202546b0
-- name    : P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_lev_lam_congr__4909202546b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:14:32.070482+00:00
-- url     : https://prove2.me/theorems/9b5a61a7-fd71-548d-919e-cf40bf63e767
-- title:
--   P2 M Global Theory Mem R3 Lift Brg Act Q lev lam congr  4909202546b0: P2 M Global Theory Mem R3 Lift Brg Act Q lev lam congr  4909202546b0
-- statement:
--   The P2 M Global Theory Mem R3 Lift Brg Act Q lev lam congr  4909202546b0 construction uses the P2 M Global Theory Mem R3 Lift Brg Act Q lev lam congr  4909202546b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagLiftTranslationMemTypeLevelCharacter.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagLiftTranslationMemTypeLevelCharacter.lean#L96-L100

import Mathlib
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParLevOfQ
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_b1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionConjFrameEqCastReductionAtLevelPrimeStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterInvMulDiagEmbeddingEqCharDetStatement
import Definitions.hex_86.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricCharacterInvEqInvDetBlockStatement
import Definitions.hex_2d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterComplexEqLevelCharacterStatement
import Definitions.hex_6a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistResidueCharacterComplexEqLevelCharacterStatement
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagLiftTranslationMemTypeLevelCharacter
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ

theorem P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_lev_lam_congr__4909202546b0 {κ K : Type} [CommRing κ] [Field K] {n : ℕ} {l l' : Formalism.L2.Col.Lev κ K n} (e : l = l')
    {x x' : GL (Fin n) κ} (hx : x ∈ l.H) (hx' : x' ∈ l'.H) (ex : x = x') : l.lam ⟨x, hx⟩ = l'.lam ⟨x', hx'⟩ := by sorry

alias «GlobalTheory».«Mem».«R3».«LiftBrg».«ActQ».«lev_lam_congr'» := P2M_GlobalTheory_Mem_R3_LiftBrg_ActQ_lev_lam_congr__4909202546b0
