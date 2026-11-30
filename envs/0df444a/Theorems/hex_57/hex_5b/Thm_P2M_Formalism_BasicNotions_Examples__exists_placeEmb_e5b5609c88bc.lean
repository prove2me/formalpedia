-- Prove2me | Theorems.hex_57.hex_5b.Thm_P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc
-- name    : P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:37:15.293995+00:00
-- url     : https://prove2.me/theorems/575b2f11-699c-5586-b984-0e734ddf55f9
-- title:
--   P2 M Formalism Basic Notions Examples  exists place Emb e5b5609c88bc: P2 M Formalism Basic Notions Examples  exists place Emb e5b5609c88bc
-- statement:
--   The P2 M Formalism Basic Notions Examples  exists place Emb e5b5609c88bc construction uses the P2 M Formalism Basic Notions Examples  exists place Emb e5b5609c88bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L74-L89

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc (D : D7) (w : D.what₂.places.Pl) [Fact (D.what₂.places.resChar w).Prime] :
    ∃ (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w])
      (iL : D.what₂.LL →+* ℂ_[D.what₂.places.resChar w]),
      (∀ x, ∃ hx : D.what₂.embLL x ∈ algebraicClosure ℚ ℂ, iL x = lam ⟨D.what₂.embLL x, hx⟩) ∧
      ∀ x, x ∈ intW D.what₂.places w ↔ ‖iL x‖ ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exists_placeEmb» := P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc
