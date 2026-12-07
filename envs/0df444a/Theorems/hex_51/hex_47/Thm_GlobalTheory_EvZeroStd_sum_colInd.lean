-- Prove2me | Theorems.hex_51.hex_47.Thm_GlobalTheory_EvZeroStd_sum_colInd
-- name    : GlobalTheory.EvZeroStd.sum_colInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:29:39.815191+00:00
-- url     : https://prove2.me/theorems/51473cda-80cb-5563-ba69-5d01a9f45411
-- title:
--   Ev Zero Std: sum col Ind
-- statement:
--   The Ev Zero Std construction uses the sum col Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L197-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L197-L239

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EvZeroStd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.EvZeroStd.sum_colInd {m n : ℕ} {ϖ : kˣ} (hϖ : GlobalTheory.SplitFlip.IsUnif ϖ) (c : ℕ) (j₀ : Fin n)
    [Fintype (𝒪[k] ⧸ IsLocalRing.maximalIdeal 𝒪[k] ^ c)] :
    (∑ ρ : Fin m → 𝒪[k] ⧸ IsLocalRing.maximalIdeal 𝒪[k] ^ c, fun Z : Matrix (Fin m) (Fin n) k =>
      colInd (ϖ ^ c) j₀ (Z + Matrix.vecMulVec (fun i => ((Quotient.out (ρ i) : 𝒪[k]) : k)) (Pi.single j₀ 1))) =
      Set.indicator {Z | ∀ i j, Z i j ∈ 𝒪[k]} 1 := by sorry
