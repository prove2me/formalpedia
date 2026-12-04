-- Prove2me | Theorems.hex_a2.hex_f1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_img_lemma_843f5170784c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_img_lemma_843f5170784c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:17.742824+00:00
-- url     : https://prove2.me/theorems/a2f1d54a-2404-57df-8f27-8d787b8cf6b0
-- title:
--   P2 M Formalism Basic Notions Examples  NZ img lemma 843f5170784c: P2 M Formalism Basic Notions Examples  NZ img lemma 843f5170784c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ img lemma 843f5170784c construction uses the P2 M Formalism Basic Notions Examples  NZ img lemma 843f5170784c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L106-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L106-L131

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)
variable (hO : OFull D)
omit [FiniteDimensional ℂ EE]

theorem P2M_Formalism_BasicNotions_Examples__NZ_img_lemma_843f5170784c {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ)
    {O : Type} [CommRing O] (f : O →+* K) (hf : ∀ z : K, (∃ y, f y = z) ↔ ∃ c : 𝓞 K, z = (c : K))
    (h : n ≤ a) (Vs : Set (En a)) (hV : ∀ y, secB b a y ∈ Vs) (y : Fin n → K) :
    jB σ b y ∈ prB b a h '' ((oB (eb a) (σ.comp f)).carrier ∩ Vs) ↔ y ∈ (_root_.Formalism.BasicNotions.Examples₂.NZ.stdH K n).L := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«img_lemma» := P2M_Formalism_BasicNotions_Examples__NZ_img_lemma_843f5170784c
