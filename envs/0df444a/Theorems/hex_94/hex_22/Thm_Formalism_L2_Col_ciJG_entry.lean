-- Prove2me | Theorems.hex_94.hex_22.Thm_Formalism_L2_Col_ciJG_entry
-- name    : Formalism.L2.Col.ciJG_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:22:23.369514+00:00
-- url     : https://prove2.me/theorems/94228108-8e51-5fe1-a529-8c0691bbae12
-- title:
--   Col: ci JG entry
-- statement:
--   The Col construction uses the ci JG entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L463-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L463-L473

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

theorem Formalism.L2.Col.ciJG_entry (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {k₀ r0 t n c : ℕ} (hfr : c = 0 ∨ k₀ = n)
    {r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hr : r ∈ LocE.JG P q k₀ r0 t n c) {g : Sp E n ≃ₗ[E] Sp E n}
    (hg : ∀ x, r (Loc.inX E n c x) = Loc.inX E n c (g x)) {s : ℕ} (hs : s < r0 ∨ ∃ i, s = r0 + i * t)
    {l l' : Fin n} (h1 : l'.1 < s) (h2 : s ≤ l.1) : redP P (g (Pi.single l' 1) l) = 0 := by sorry
