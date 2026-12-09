-- Prove2me | Theorems.hex_b5.hex_ab.Thm_Formalism_L2_Col_Val_bw
-- name    : Formalism.L2.Col.Val.bw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:43:23.244264+00:00
-- url     : https://prove2.me/theorems/b5ab700c-2c45-54a3-8d5b-32c6cd604987
-- title:
--   Val: bw
-- statement:
--   The Val construction uses the bw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwP.lean#L47-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwP.lean#L47-L89

import Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Definitions.hex_9d.hex_eb.Def_Formalism_LocalToGlobal_Columns_TiedValLat
import Definitions.hex_77.hex_a0.Def_Formalism_LocalToGlobal_Columns_TiedValBwP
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ)

theorem Formalism.L2.Col.Val.bw (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K))
    (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ)) (Q : ValCrd W Λ σ₀ u i)
    (Pv : {P // P ∈ Pr.vT u} → Ideal (𝓞 X.E)) (hPv : ∀ v, Pv v = v.1.asIdeal) :
    Val.Bw W Λ hc hX hPr σ₀ hσ u i Pl pw Q Pv := by sorry
