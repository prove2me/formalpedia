-- Prove2me | Theorems.hex_58.hex_56.Thm_Formalism_L2_Col_tam_diaL
-- name    : Formalism.L2.Col.tam_diaL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:39.165425+00:00
-- url     : https://prove2.me/theorems/58561a3c-33aa-5ef3-8126-847bab2d11e8
-- title:
--   Col: tam dia L
-- statement:
--   The Col construction uses the tam dia L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L181-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L181-L190

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {ST SG : Finset (Pl E)}
omit [NeZero n]

theorem Formalism.L2.Col.tam_diaL (d : DecoSet E n ST SG) (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) :
    (d.dia1 P a).1.L = d.1.L ∧ (∀ y, (d.dia1 P a).1.f P y = a.1 * d.1.f P y) ∧
      ∀ P' : ST, P' ≠ P → (d.dia1 P a).1.f P' = d.1.f P' := by sorry
