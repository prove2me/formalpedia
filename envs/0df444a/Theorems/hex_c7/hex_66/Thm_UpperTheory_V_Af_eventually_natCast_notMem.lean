-- Prove2me | Theorems.hex_c7.hex_66.Thm_UpperTheory_V_Af_eventually_natCast_notMem
-- name    : UpperTheory.V.Af.eventually_natCast_notMem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:18:30.824474+00:00
-- url     : https://prove2.me/theorems/c766d784-7251-524d-a440-ffe14b3eb890
-- title:
--   Af: eventually nat Cast not Mem
-- statement:
--   The Af construction uses the eventually nat Cast not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CountSys.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CountSys.lean#L100-L111

import Mathlib
import Definitions.hex_26.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsoOfFrob
import Definitions.hex_af.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CountSys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Af
open NumberField IsDedekindDomain

theorem UpperTheory.V.Af.eventually_natCast_notMem {F : Type} [Field F] [NumberField F] {M : ℕ} (hM : M ≠ 0) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 F) in Filter.cofinite, (M : 𝓞 F) ∉ w.asIdeal := by sorry
