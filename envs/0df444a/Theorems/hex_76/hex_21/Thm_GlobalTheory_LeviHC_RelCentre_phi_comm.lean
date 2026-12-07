-- Prove2me | Theorems.hex_76.hex_21.Thm_GlobalTheory_LeviHC_RelCentre_phi_comm
-- name    : GlobalTheory.LeviHC.RelCentre.phi_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:04:46.130727+00:00
-- url     : https://prove2.me/theorems/7621449f-3c54-5801-9eb1-ee2c8ca6b967
-- title:
--   Rel Centre: phi comm
-- statement:
--   The Rel Centre construction uses the phi comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeCentre.lean#L52-L59

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_2a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentre
import Theorems.hex_6c.hex_d4.Thm_Formalism_REAL_polar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.LeviHC.RelCentre.phi_comm (hX : Formalism.REAL.GlRel X) (d : ℕ) {k : ℕ} (b : Fin k → A) (hb : ∀ i a c, X a c * b i = b i * X a c)
    (N : Matrix ((Fin d → Fin n) × Fin k) ((Fin d → Fin n) × Fin k) ℂ) (a c : Fin n) :
    X a c * phi X d b N - phi X d b N * X a c =
      phi X d b (blockDiagonal (fun _ => polar n d a c) * N - N * blockDiagonal (fun _ => polar n d a c)) := by sorry
