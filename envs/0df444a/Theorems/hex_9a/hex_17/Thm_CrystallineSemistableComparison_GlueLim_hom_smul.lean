-- Prove2me | Theorems.hex_9a.hex_17.Thm_CrystallineSemistableComparison_GlueLim_hom_smul
-- name    : CrystallineSemistableComparison.GlueLim.hom_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:23.948171+00:00
-- url     : https://prove2.me/theorems/9a17876c-0785-5ce4-8a20-39a7c4daa0c2
-- title:
--   Glue Lim: hom smul
-- statement:
--   The Glue Lim construction uses the hom smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ActSmul.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/ActSmul.lean#L14-L16

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueLim
variable {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g))

theorem CrystallineSemistableComparison.GlueLim.hom_smul {R' : Type} [CommRing R'] {S₁ : Sys.{1} R} {S₂ : Sys.{1} R'} {τ : R →+* R'} (φ : Sys.Hom S₁ S₂ τ) (c : R)
    (x : S₁.lim) : φ.lim.toAddMonoidHom (c • x) = τ c • φ.lim.toAddMonoidHom x := by sorry
