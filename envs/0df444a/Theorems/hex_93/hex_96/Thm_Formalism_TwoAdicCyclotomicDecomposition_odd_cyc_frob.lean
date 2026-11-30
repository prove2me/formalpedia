-- Prove2me | Theorems.hex_93.hex_96.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_cyc_frob
-- name    : Formalism.TwoAdicCyclotomicDecomposition.odd_cyc_frob
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:11:44.921906+00:00
-- url     : https://prove2.me/theorems/9396606a-385b-4b59-8635-5b1b5c6b2dad
-- title:
--   Two Adic Cyclotomic Decomposition: odd cyc frob
-- statement:
--   The Two Adic Cyclotomic Decomposition construction uses the odd cyc frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TameInertiaTowers/CentralOrderTwo/OddEqOneOfSubOneMem.lean#L178-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TameInertiaTowers/CentralOrderTwo/OddEqOneOfSubOneMem.lean#L178-L192

import Mathlib
import Definitions.hex_a4.hex_c9.Def_Formalism_TameInertiaTowers_StatementField
import Definitions.hex_df.hex_11.Def_Formalism_TameInertiaTowers_InvLength
import Definitions.hex_60.hex_ac.Def_Formalism_TameInertiaTowers_CentralOrderTwo_NormalOrderTwoCentral
import Definitions.hex_e5.hex_e2.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OddEqOneOfSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal
noncomputable section
open Formalism Formalism.TwoAdicCyclotomicDecomposition

theorem Formalism.TwoAdicCyclotomicDecomposition.odd_cyc_frob {L : Type} [Field L] [NumberField L] {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (2 ^ n)) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] (σ : Gal(L/ℚ))
    (H : IsArithFrobAt ℤ σ P) :
    ((hζ.autToPow ℚ σ : ZMod (2 ^ n))) = (p : ZMod (2 ^ n)) := by sorry
