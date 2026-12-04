-- Prove2me | Theorems.hex_9c.hex_59.Thm_Formalism_L2_Col_ciEntB_X
-- name    : Formalism.L2.Col.ciEntB_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:22:49.935202+00:00
-- url     : https://prove2.me/theorems/9c5945e6-2c33-5ddf-afa6-3cdf52372df9
-- title:
--   Col: ci Ent B X
-- statement:
--   The Col construction uses the ci Ent B X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L922-L927
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L922-L927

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

theorem Formalism.L2.Col.ciEntB_X {k₀ n c : ℕ} (hfr : c = 0 ∨ k₀ = n) (ex ex' : ℕ → ℕ) {r : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} {g : Sp E n ≃ₗ[E] Sp E n}
    (hrg : ∀ x, r (Loc.inX E n c x) = Loc.inX E n c (g x)) {p p' : ℕ} (hp : p < n) (hp' : p' < n) :
    LocE.entB q k₀ c n c n ex' ex r.toLinearMap p p' = g (Pi.single ⟨p', hp'⟩ 1) ⟨p, hp⟩ := by sorry
