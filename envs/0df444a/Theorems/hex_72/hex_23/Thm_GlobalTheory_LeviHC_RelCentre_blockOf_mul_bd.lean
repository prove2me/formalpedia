-- Prove2me | Theorems.hex_72.hex_23.Thm_GlobalTheory_LeviHC_RelCentre_blockOf_mul_bd
-- name    : GlobalTheory.LeviHC.RelCentre.blockOf_mul_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:32.297434+00:00
-- url     : https://prove2.me/theorems/72231fa2-3a58-59f8-8385-7a2254e9bae2
-- title:
--   Rel Centre: block Of mul bd
-- statement:
--   The Rel Centre construction uses the block Of mul bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L37-L40

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_2a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open Matrix GlobalTheory.SmoothForms
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.RelCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {X : Fin n → Fin n → A}
variable {m o : Type} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]

theorem GlobalTheory.LeviHC.RelCentre.blockOf_mul_bd (P : o → Matrix m m ℂ) (N : Matrix (m × o) (m × o) ℂ) (i : o) :
    blockOf (N * blockDiagonal P) i = blockOf N i * P i := by sorry
