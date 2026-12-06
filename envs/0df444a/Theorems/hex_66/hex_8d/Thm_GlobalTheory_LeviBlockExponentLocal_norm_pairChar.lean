-- Prove2me | Theorems.hex_66.hex_8d.Thm_GlobalTheory_LeviBlockExponentLocal_norm_pairChar
-- name    : GlobalTheory.LeviBlockExponentLocal.norm_pairChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:24.829915+00:00
-- url     : https://prove2.me/theorems/668dcf2d-cde9-5c51-8ec2-d7074838f0c5
-- title:
--   Levi Block Exponent Local: norm pair Char
-- statement:
--   The Levi Block Exponent Local construction uses the norm pair Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L59-L61

import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.LeviBlockExponentLocal GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LeviBlockExponentLocal.norm_pairChar (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ) (hχ : ∀ j y, ‖((χ j y : ℂˣ) : ℂ)‖ = 1)
    (z : Levi k (fun j : Fin 2 => Fin (b j))) : ‖((pairChar k b χ z : ℂˣ) : ℂ)‖ = 1 := by sorry
