-- Prove2me | Theorems.hex_d9.hex_43.Thm_GlobalTheory_UPel_HT_TateCompare_exists_simSys
-- name    : GlobalTheory.UPel.HT.TateCompare.exists_simSys
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:06.519867+00:00
-- url     : https://prove2.me/theorems/d9438f30-8877-57e5-8c6c-be22b29acaf9
-- title:
--   Tate Compare: exists sim Sys
-- statement:
--   The Tate Compare construction uses the exists sim Sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimSys.lean#L69-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSimSys.lean#L69-L136

import Mathlib
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_44.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimSys
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.TateCompare
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
variable {k : Type} [Field k] {Q : Type} [Group Q] {act : D.O → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}

theorem GlobalTheory.UPel.HT.TateCompare.exists_simSys : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (N M₁ : ℕ), 0 < N → 0 < M₁ → (N * M₁).Coprime p →
    ∀ (k : Type) [Field k] (Q : Type) [Group Q] (act : D.O → Q → Q) (e : ℕ → Q → Q → kˣ → Prop),
    (∀ n q q' z z', e n q q' z → e n q q' z' → z = z') → ∀ (I₁ I₂ : TateIsoO D k Q act e),
    (∀ y, I₁.ev N y = I₂.ev N y) →
    ∃ t : SimSys D N (N * M₁), ∀ y, I₂.ev (N * M₁) y = I₁.ev (N * M₁) (t.g (N * M₁) y) := by sorry
