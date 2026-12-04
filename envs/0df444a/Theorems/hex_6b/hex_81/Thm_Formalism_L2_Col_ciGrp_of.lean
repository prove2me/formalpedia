-- Prove2me | Theorems.hex_6b.hex_81.Thm_Formalism_L2_Col_ciGrp_of
-- name    : Formalism.L2.Col.ciGrp_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:26.86841+00:00
-- url     : https://prove2.me/theorems/6b81c26a-08df-5654-a6a4-9b92b3232b15
-- title:
--   Col: ci Grp of
-- statement:
--   The Col construction uses the ci Grp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L904-L920
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L904-L920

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

theorem Formalism.L2.Col.ciGrp_of (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {k₀ r0 t n c a : ℕ} {bl : List ℕ}
    (hfr : c = 0 ∨ k₀ = n) (ha : a ≤ r0)
    (hblk : ∀ i j : Fin n, coarse a bl j.1 < coarse a bl i.1 → ∃ s, (s < r0 ∨ ∃ i', s = r0 + i' * t) ∧ j.1 < s ∧ s ≤ i.1)
    (hbar : GL (Fin n) (𝓞 E ⧸ P.asIdeal)) {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ Loc.prX (Loc.Cbe (LocE.JG P q k₀ r0 t n c) 1))
    (hred : ∀ x ∈ stdAt E n P, redV P (g x) = hbar.1.mulVec (redV P x)) : hbar ∈ uniUT n (𝓞 E ⧸ P.asIdeal) a bl := by sorry
