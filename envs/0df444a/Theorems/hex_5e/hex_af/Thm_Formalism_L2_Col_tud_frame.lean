-- Prove2me | Theorems.hex_5e.hex_af.Thm_Formalism_L2_Col_tud_frame
-- name    : Formalism.L2.Col.tud_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:49:52.208656+00:00
-- url     : https://prove2.me/theorems/5eaf40b4-d2bc-5004-9f2b-39affd36172a
-- title:
--   Col: tud frame
-- statement:
--   The Col construction uses the tud frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L102-L112

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)

theorem Formalism.L2.Col.tud_frame {Q : StepCrd Pr σ₀ (R.N i) fun c : StCl W Λ u i => (tudR W Λ u i c).1.L}
    (eY : FrS X σ₀ (R.N i) ≃ Frames (gramC Q.J Q.emb)) (hW : ∀ s, (eY s).1 = s.1) (hemb : Q.emb = X.embC σ₀)
    (γ : GL (Fin (R.N i)) X.E) {s s' : FrS X σ₀ (R.N i)} (hs : IsTr (atInf Q.emb γ.1) (eY s') (eY s)) :
    frMul σ₀ γ⁻¹ s = s' := by sorry
