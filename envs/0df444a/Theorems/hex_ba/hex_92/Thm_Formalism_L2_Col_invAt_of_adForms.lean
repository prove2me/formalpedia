-- Prove2me | Theorems.hex_ba.hex_92.Thm_Formalism_L2_Col_invAt_of_adForms
-- name    : Formalism.L2.Col.invAt_of_adForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:48:47.414478+00:00
-- url     : https://prove2.me/theorems/ba9212e9-6e3f-587d-8f74-c0ad2f676cf3
-- title:
--   Col: inv At of ad Forms
-- statement:
--   The Col construction uses the inv At of ad Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L209-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L209-L237

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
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
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)
variable {L}

theorem Formalism.L2.Col.invAt_of_adForms (hS : DecoPtSurj hc n ST SG) (hL : IsLevOf hc σ₀ Λ L (ST := ST))
    (g : UPts hc.sig (1 : Matrix (Fin n) (Fin n) X.E) (FiniteAdeleRing (𝓞 X.F) X.F) → FrS X σ₀ n → ℂ)
    (hg : g ∈ AdForms L (embAt σ₀ X.emb) lam) :
    (roundEv σ₀ hσ lam Lf Λ).InvAt
      (fun c => g (ptOfD hc n ST SG c₀ ((formGSD (roundPk X lam Lf) Λ).outSec.rep c))) := by sorry
