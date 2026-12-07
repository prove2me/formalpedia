-- Prove2me | Theorems.hex_96.hex_52.Thm_GlobalTheory_Mem_R3_LiftBrg_ActQ_inv_redZ_mul_g0Hat_type
-- name    : GlobalTheory.Mem.R3.LiftBrg.ActQ.inv_redZ_mul_g0Hat_type
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:13:20.275485+00:00
-- url     : https://prove2.me/theorems/965299fd-d1c2-5ae8-895d-5328e8722bfe
-- title:
--   Act Q: inv red Z mul g0 Hat type
-- statement:
--   The Act Q construction uses the inv red Z mul g0 Hat type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagLiftTranslationMemTypeLevelCharacter.lean#L126-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagLiftTranslationMemTypeLevelCharacter.lean#L126-L263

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
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv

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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.ActQ
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.R3.LiftBrg.ActQ.inv_redZ_mul_g0Hat_type : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r), I.Ok → ValsIn I → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → ∀ (i : Fin X.toD7.R.m) (t : TupU I U) (A k : GL (Fin X.B.R.nV) (LiftBrg.EA X)), LiftBrg.FrameOK X I U i t A k →
    ∀ κ : (levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).Q,
      ∃ hh : (LiftBrg.ActQ.redZ X I U L i t A k κ)⁻¹ *
          Formalism.L2.Col.unipotentGroupBlockEmbedding (X.B.primes px) I.sel t.1 (Formalism.L2.Col.r_le_nV X.B.R) (LiftBrg.ActQ.redQ X I U L eG i t κ) ∈
          (Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.grp,
        X.toD7.what₂.embLL (((Formalism.L2.Col.mtTyKK I.Ch I.sel t.1 ((i : ℕ) + 1)).inv.chr ⟨_, hh⟩ : X.B.fields.Kˣ) : X.B.fields.K) =
          (((levEnv (Vc X.toD7 i) (L.βV i) (L.datVt i t)).ch κ : ℂˣ) : ℂ) := by sorry
