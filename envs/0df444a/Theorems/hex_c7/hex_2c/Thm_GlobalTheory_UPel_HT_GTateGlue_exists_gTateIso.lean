-- Prove2me | Theorems.hex_c7.hex_2c.Thm_GlobalTheory_UPel_HT_GTateGlue_exists_gTateIso
-- name    : GlobalTheory.UPel.HT.GTateGlue.exists_gTateIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:04:31.60717+00:00
-- url     : https://prove2.me/theorems/c72cbcd6-db4a-5a19-8430-b1f9f3bde4f9
-- title:
--   GTate Glue: exists g Tate Iso
-- statement:
--   The GTate Glue construction uses the exists g Tate Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHolomorphicSectionOfAnalytic.lean#L106-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHolomorphicSectionOfAnalytic.lean#L106-L193

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCommutatorPairingConstHolomorphicFamilyAn
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitive
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicSectionOfAnalytic
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.GTateGlue

theorem GlobalTheory.UPel.HT.GTateGlue.exists_gTateIso {p : ℕ} [Fact p.Prime] (D : Datum p) {k : Type} [Field k] {Q : Type} [CommGroup Q]
    (act : D.O → Q → Q) (hact : ∀ c q r, act c (q * r) = act c q * act c r) (W : ℕ → Q → Q → kˣ → Prop)
    (hW : ∀ (a b : ℕ) (q r : Q) (c : kˣ), 0 < a → 0 < b → a.Coprime b → q ^ (a * b) = 1 → r ^ (a * b) = 1 →
      W a (q ^ b) (r ^ b) (c ^ b) → W b (q ^ a) (r ^ a) (c ^ a) → W (a * b) q r c)
    (I : TateIsoO D k Q act W) (ζ : ℕ → kˣ) (ev : ℕ → D.La → Q)
    (h₁ : ∀ e, IsPrimitiveRoot (ζ e) (p ^ e)) (h₂ : ∀ e, ζ (e + 1) ^ p = ζ e)
    (h₃ : ∀ e y z, ev e (y + z) = ev e y * ev e z) (h₄ : ∀ e (c : D.O) y, ev e (c • y) = act c (ev e y))
    (h₅ : ∀ e y, ev e y = 1 ↔ ∃ z, y = p ^ e • z) (h₆ : ∀ e (q : Q), q ^ (p ^ e) = 1 ↔ ∃ y, ev e y = q)
    (h₇ : ∀ e y, ev (e + 1) y ^ p = ev e y)
    (h₈ : ∀ e y z, W (p ^ e) (ev e y) (ev e z) (ζ e ^ (2 * D.EF y z))) :
    ∃ J : GTateIso D.toG k Q act W, ∀ n, 0 < n → n.Coprime p → ∀ y, J.ev n y = I.ev n y := by sorry
