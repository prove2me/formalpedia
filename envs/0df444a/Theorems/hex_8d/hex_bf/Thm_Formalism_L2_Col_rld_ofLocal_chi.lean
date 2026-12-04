-- Prove2me | Theorems.hex_8d.hex_bf.Thm_Formalism_L2_Col_rld_ofLocal_chi
-- name    : Formalism.L2.Col.rld_ofLocal_chi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:55.872897+00:00
-- url     : https://prove2.me/theorems/8dbf8a14-194d-5818-86ab-a9ee7f575d17
-- title:
--   Col: rld of Local chi
-- statement:
--   The Col construction uses the rld of Local chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelDiv.lean#L168-L173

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
omit [StarRing E]

theorem Formalism.L2.Col.rld_ofLocal_chi (Hl : ∀ PP : SG, Subgroup (GL (Fin r) (kP PP.1))) (cl : ∀ PP : SG, Hl PP →* Kˣ)
    (y : (Subgroup.pi Set.univ Hl : Subgroup (Formalism.L2.DIV.G0 SG r))) :
    (Formalism.L2.DIV.LevelP.ofLocal Hl cl).chi y = ∏ PP : SG, cl PP ⟨y.1 PP, y.2 PP (Set.mem_univ PP)⟩ := by sorry
