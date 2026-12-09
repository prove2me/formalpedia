-- Prove2me | Theorems.hex_89.hex_d7.Thm_Formalism_L2_Col_tud_trPt
-- name    : Formalism.L2.Col.tud_trPt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:49:48.439006+00:00
-- url     : https://prove2.me/theorems/89d7c6ca-f1f5-5d5a-9b44-a7609f68422f
-- title:
--   Col: tud tr Pt
-- statement:
--   The Col construction uses the tud tr Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDn.lean#L91-L100

import Definitions.hex_04.hex_d2.Def_Formalism_LocalToGlobal_Columns_TiedUpDnB
import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp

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

theorem Formalism.L2.Col.tud_trPt (d₁ : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs) (γ : URat hc (R.N i)) (κ : levU hc (R.N i) (Pr.vT u) Pr.vGs (Λ i).grp)
    (hγ : ratHom hc (R.N i) γ = ((stepGSD W Λ u i).outSec.mv d₁).1)
    (hκ : levRed hc (R.N i) (Pr.vT u) Pr.vGs (Λ i).grp κ = ((stepGSD W Λ u i).outSec.mv d₁).2)
    (h : FrS X σ₀ (R.N i) → ℂ) (s : FrS X σ₀ (R.N i)) :
    (stepEv W Λ σ₀ hσ u i).trPt d₁ h s =
      (((levTyp ((Units.map σ₀.toMonoidHom).comp (Λ i).chr) κ)⁻¹ : ℂˣ) : ℂ) * h (frMul σ₀ (γ : GL (Fin (R.N i)) X.E)⁻¹ s) := by sorry
