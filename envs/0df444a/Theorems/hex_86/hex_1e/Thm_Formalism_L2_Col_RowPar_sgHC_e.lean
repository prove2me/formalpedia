-- Prove2me | Theorems.hex_86.hex_1e.Thm_Formalism_L2_Col_RowPar_sgHC_e
-- name    : Formalism.L2.Col.RowPar.sgHC_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:57.183898+00:00
-- url     : https://prove2.me/theorems/861ec05b-2bd8-5487-98cd-9574e6079c2b
-- title:
--   Row Par: sg HC e
-- statement:
--   The Row Par construction uses the sg HC e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L163-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L163-L171

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)

theorem Formalism.L2.Col.RowPar.sgHC_e (S : RowPar R) (B ρ : ℕ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ R.t) :
    S.sgHC (R.k - 1 + B * (R.t + 1) + ρ) = sh R - S.eAt B + ((R.t : ℚ) - 1) / 2 - ((ρ : ℚ) - 1) := by sorry
