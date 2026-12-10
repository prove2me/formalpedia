-- Prove2me | Theorems.hex_61.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_inWjRg_rename
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.inWjRg_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:02:40.404161+00:00
-- url     : https://prove2.me/theorems/6132098d-00f2-5df7-a4da-e4ae65f891e0
-- title:
--   Genus Gluing: in Wj Rg rename
-- statement:
--   The Genus Gluing construction uses the in Wj Rg rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L103-L111

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O]

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.inWjRg_rename (w : O) (r : ℕ) {ι ι' : Type} (LL : LiftLetters ι) (LL' : LiftLetters ι') (e : ι → ι')
    (he : Function.Injective e) (hvec : ∀ i, LL'.vec (e i) = LL.vec i)
    (hpos : ∀ i, LL'.pos (e i) % (f : ℤ) = LL.pos i % (f : ℤ)) {k k' : ℕ} (hk : k = k')
    (g : Matrix (Fin k') (Fin k') (WF p f)) (F : MvPolynomial (ι × Fin k) (KK O)) (j : ℕ) :
    InWjRg p f O w r LL' g (rename (renV e hk) F) j ↔
      InWjRg p f O w r LL (g.submatrix (Fin.cast hk) (Fin.cast hk)) F j := by sorry
