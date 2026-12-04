-- Prove2me | Theorems.hex_59.hex_56.Thm_Formalism_L2_Col_rlc_mem_hat_baseLb
-- name    : Formalism.L2.Col.rlc_mem_hat_baseLb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:55:56.210208+00:00
-- url     : https://prove2.me/theorems/5956ac53-0009-5726-8314-170689e9ca47
-- title:
--   Col: rlc mem hat base Lb
-- statement:
--   The Col construction uses the rlc mem hat base Lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L371-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L371-L433

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.rlc_mem_hat_baseLb (z : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) :
    z ∈ Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (baseLb E n ST) ↔
      ∃ h : ∀ i, z i ∈ Formalism.L2.Herm.intAf F E, ∀ P ∈ ST, Formalism.L2.DIV.resS F P ⟨z (lastIdx n), h _⟩ = 0 := by sorry
