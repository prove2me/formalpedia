-- Prove2me | Theorems.hex_86.hex_2d.Thm_P2M_GlobalTheory_ChainTheta_mem_mulLat__a9407791fc1c
-- name    : P2M_GlobalTheory_ChainTheta_mem_mulLat__a9407791fc1c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:34.035381+00:00
-- url     : https://prove2.me/theorems/862de011-df64-532e-8838-3f8e43840caa
-- title:
--   P2 M Global Theory Chain Theta mem mul Lat  a9407791fc1c: P2 M Global Theory Chain Theta mem mul Lat  a9407791fc1c
-- statement:
--   The P2 M Global Theory Chain Theta mem mul Lat  a9407791fc1c construction uses the P2 M Global Theory Chain Theta mem mul Lat  a9407791fc1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuotOfReps.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuotOfReps.lean#L86-L90

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_57.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotOfReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ChainTheta
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_ChainTheta_mem_mulLat__a9407791fc1c {H : Type} [AddCommGroup H] [Module (𝓞 E) H] (c : ℕ) (M : Submodule (𝓞 E) H) (w : H) :
    w ∈ mulLat c M ↔ ∃ y ∈ M, (c : 𝓞 E) • y = w := by sorry

alias «GlobalTheory».«ChainTheta».«mem_mulLat'» := P2M_GlobalTheory_ChainTheta_mem_mulLat__a9407791fc1c
