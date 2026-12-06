-- Prove2me | Theorems.hex_9c.hex_e3.Thm_P2M_GlobalTheory_ThetaQuasiRat_thetaSum_smul__28143983ac2c
-- name    : P2M_GlobalTheory_ThetaQuasiRat_thetaSum_smul__28143983ac2c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T22:39:22.982202+00:00
-- url     : https://prove2.me/theorems/9ce32ef2-1f4b-5f3a-9198-bb92281947bc
-- title:
--   P2 M Global Theory Theta Quasi Rat theta Sum smul  28143983ac2c: P2 M Global Theory Theta Quasi Rat theta Sum smul  28143983ac2c
-- statement:
--   The P2 M Global Theory Theta Quasi Rat theta Sum smul  28143983ac2c construction uses the P2 M Global Theory Theta Quasi Rat theta Sum smul  28143983ac2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformRationalTranslateQuasiInvariant.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformRationalTranslateQuasiInvariant.lean#L28-L30

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaQuasiRat

theorem P2M_GlobalTheory_ThetaQuasiRat_thetaSum_smul__28143983ac2c (F : Type) [Field F] [NumberField F] {κ : Type} (c : ℂ) (φ : (κ → AdeleRing (𝓞 F) F) → ℂ) :
    GlobalTheory.WeilM.thetaSum F (c • φ) = c * GlobalTheory.WeilM.thetaSum F φ := by sorry

alias «GlobalTheory».«ThetaQuasiRat».«thetaSum_smul'» := P2M_GlobalTheory_ThetaQuasiRat_thetaSum_smul__28143983ac2c
