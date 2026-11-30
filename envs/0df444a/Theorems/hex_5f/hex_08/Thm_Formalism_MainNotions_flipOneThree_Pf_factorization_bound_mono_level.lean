-- Prove2me | Theorems.hex_5f.hex_08.Thm_Formalism_MainNotions_flipOneThree_Pf_factorization_bound_mono_level
-- name    : Formalism.MainNotions.flipOneThree.Pf.factorization_bound_mono_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:17.216954+00:00
-- url     : https://prove2.me/theorems/5f08f86c-5aa0-5870-b952-49bf828bfbef
-- title:
--   Pf: factorization bound mono level
-- statement:
--   The Pf construction uses the factorization bound mono level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L74-L81

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.factorization_bound_mono_level {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) {t t' : ℕ} (h : t ≤ t')
    (c : ℕ) (e : Edge R.W R.Qq (m + 1)) {n : ℕ} {D : ℝ} (hf : FacL R lam0 t c e n D) : FacL R lam0 t' c e n D := by sorry
