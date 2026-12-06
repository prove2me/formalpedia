-- Prove2me | Theorems.hex_be.hex_79.Thm_GlobalTheory_ThetaDenom_fin_step
-- name    : GlobalTheory.ThetaDenom.fin_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:06:49.143623+00:00
-- url     : https://prove2.me/theorems/be79a3ee-6ea0-5271-9835-e99db71aca4e
-- title:
--   Theta Denom: fin step
-- statement:
--   The Theta Denom construction uses the fin step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulIntSingle.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulIntSingle.lean#L38-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.ThetaDenom

theorem GlobalTheory.ThetaDenom.fin_step {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] [DecidableEq κ] (ψ : AddChar (AF F) ℂ)
    (K : ℕ) (Ψ : (κ → AF F) → ℂ) (hfix : ∀ y, IsMulInt F K y → schr ψ (0, y) Ψ = Ψ) (ξ : κ → F)
    (hξ : Ψ (fun j => algebraMap F (AF F) (ξ j)) ≠ 0) (i : κ) (t : AF F) (ht0 : t.1 = 0)
    (ht1 : ∀ v, ‖evFin F v t‖ ≤ 1) : ψ (algebraMap F (AF F) ((K : F) * ξ i) * t) = 1 := by sorry
