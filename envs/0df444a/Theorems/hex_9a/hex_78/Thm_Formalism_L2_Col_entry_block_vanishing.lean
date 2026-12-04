-- Prove2me | Theorems.hex_9a.hex_78.Thm_Formalism_L2_Col_entry_block_vanishing
-- name    : Formalism.L2.Col.entry_block_vanishing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:22:33.936513+00:00
-- url     : https://prove2.me/theorems/9a789704-23da-56cf-87e0-b0fc4b0ffeb0
-- title:
--   Col: entry block vanishing
-- statement:
--   The Col construction uses the entry block vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L929-L937
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L929-L937

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.entry_block_vanishing {k₀ n c : ℕ} (hfr : c = 0 ∨ k₀ = n) (ex ex' : ℕ → ℕ) {r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hr : r ∈ Loc.R1 E n c) {p : ℕ} (hp : p < n) (hc : 1 ≤ c) :
    LocE.entB q k₀ c n c n ex' ex r.toLinearMap p n = 0 := by sorry
