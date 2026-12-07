-- Prove2me | Theorems.hex_9d.hex_df.Thm_GlobalTheory_EvZeroStd_map_stdB
-- name    : GlobalTheory.EvZeroStd.map_stdB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:29:35.349481+00:00
-- url     : https://prove2.me/theorems/9ddfe3f9-2ba7-52b2-882c-a3dab09dc04f
-- title:
--   Ev Zero Std: map std B
-- statement:
--   The Ev Zero Std construction uses the map std B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L306-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitLocalSchwartzIntertwine.lean#L306-L393

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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

theorem GlobalTheory.EvZeroStd.map_stdB : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ₀ : AddChar k ℂ),
    (∀ x : k, (∀ y ∈ 𝒪[k], ψ₀ (x * y) = 1) ↔ x ∈ 𝒪[k]) →
    ∀ (ν : kˣ →* ℂˣ) (ϖ : kˣ), GlobalTheory.SplitFlip.IsUnif ϖ → ∀ (c b a' : ℕ)
    (S : (Matrix (Fin a') (Fin (b + 2 + a')) k → ℂ) → Matrix (Fin a') (Fin (b + a')) k → ℂ),
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ g ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ z : ℂ,
      S (z • f + g) = z • S f + S g) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ r : Fin a' → k,
      S (fun Z => f (Z + Matrix.vecMulVec r (Pi.single ⟨b + 1, by omega⟩ 1))) = S f) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ s : Fin a' → k,
      S (fun Z => ψ₀ (GlobalTheory.FlipMatch.pairM Z (Matrix.vecMulVec s (Pi.single 0 1))) * f Z) = S f) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ Y : Matrix (Fin a') (Fin (b + a')) k,
      S (fun Z => f (Z + Y * (insP k b a')ᵀ)) = fun Z => S f (Z + Y)) →
    (∀ f ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k), ∀ Y : Matrix (Fin a') (Fin (b + a')) k,
      S (fun Z => ψ₀ (GlobalTheory.FlipMatch.pairM Z (Y * (insP k b a')ᵀ)) * f Z) = fun Z => ψ₀ (GlobalTheory.FlipMatch.pairM Z Y) * S f Z) →
    S (Set.indicator {Z | ∀ i j, Z i j ∈ 𝒪[k]} 1) = Set.indicator {Z | ∀ i j, Z i j ∈ 𝒪[k]} 1 →
    stdB ν ϖ c (b + 2) a' ∈ SB (Matrix (Fin a') (Fin (b + 2 + a')) k) →
    S (stdB ν ϖ c (b + 2) a') = ((Nat.card 𝓀[k] : ℂ) ^ (-((c * a' : ℕ) : ℤ))) • stdB ν ϖ c b a' := by sorry
