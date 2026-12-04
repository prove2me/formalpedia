-- Prove2me | Theorems.hex_80.hex_a0.Thm_GlobalTheory_Mem_Top_hcW_injective
-- name    : GlobalTheory.Mem.Top.hcW_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:43.707767+00:00
-- url     : https://prove2.me/theorems/80a0027d-f680-5d1e-8604-d5bc17ea2ce8
-- title:
--   Top: hc W injective
-- statement:
--   The Top construction uses the hc W injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpreadLamOfLe.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpreadLamOfLe.lean#L61-L73

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowLower
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
import Definitions.hex_9e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DsPPosAndLower
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions.Examples₂ GlobalTheory.EX.WinLow

theorem GlobalTheory.Mem.Top.hcW_injective {s : Scale} {C : FC} {cD ch : ℝ} {P : PreCh} {q1 : ℕ} {a b : P.R.A → ℤ}
    {c : P.Word → Fin (P.R.k - 2) → Bool} (h : ChOK s C cD ch P q1 a b c) : Function.Injective P.hcW := by sorry
