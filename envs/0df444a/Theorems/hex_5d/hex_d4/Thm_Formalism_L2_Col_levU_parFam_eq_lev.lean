-- Prove2me | Theorems.hex_5d.hex_d4.Thm_Formalism_L2_Col_levU_parFam_eq_lev
-- name    : Formalism.L2.Col.levU_parFam_eq_lev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:07.934217+00:00
-- url     : https://prove2.me/theorems/5dd43862-3e90-5b67-941e-d6576fa717c8
-- title:
--   Col: lev U par Fam eq lev
-- statement:
--   The Col construction uses the lev U par Fam eq lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L145-L157

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable (hc : Formalism.BasicNotions.CMData F E) {n r : ℕ} [NeZero n] (h : r ≤ n) {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t)
  {SG : Finset (Pl E)} (P : LevFam E K r SG) (χ : ∀ w : SG, ℕ → (𝓞 E ⧸ w.1.asIdeal)ˣ →* Kˣ)
include ht hn

theorem Formalism.L2.Col.levU_parFam_eq_lev :
    levU hc n ∅ SG (parFam h t s P χ).grp =
      Formalism.L2.DIV.lev hc (1 : Matrix (Fin n) (Fin n) E) (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (parDat h t s P χ) := by sorry
