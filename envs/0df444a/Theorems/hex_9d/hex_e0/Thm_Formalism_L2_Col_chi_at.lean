-- Prove2me | Theorems.hex_9d.hex_e0.Thm_Formalism_L2_Col_chi_at
-- name    : Formalism.L2.Col.chi_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:58.432621+00:00
-- url     : https://prove2.me/theorems/9de0e653-b466-52a7-aa2f-5985779534aa
-- title:
--   Col: chi at
-- statement:
--   The Col construction uses the chi at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L444-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L444-L474

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)

theorem Formalism.L2.Col.chi_at (w : HeightOneSpectrum (𝓞 (gaussFields ι LL hE).E)) {p : ℕ} (hp : p.Prime)
    (hw : Ideal.absNorm w.asIdeal = p) (h2 : Nat.Coprime 2 p) (h24 : (2 : ZMod p) ^ 2 ≠ 2 ^ 4)
    (om : ∀ q : ℕ, (ZMod q)ˣ →* (CoF ι LL)ˣ) (hom : Function.Injective (om p)) :
    ∃ χ : Fin 2 → ((𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal)ˣ →* (CoF ι LL)ˣ), Function.Injective χ ∧
      ∀ q : ℕ, Ideal.absNorm w.asIdeal = q → ∀ (j : Fin 2) (a : (ZMod q)ˣ)
        (x : (𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal)ˣ),
        (x : 𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) =
          (((a : ZMod q).val : ℕ) : 𝓞 (gaussFields ι LL hE).E ⧸ w.asIdeal) →
        χ j x = om q a ^ (2 * (j.1 + 1)) := by sorry
