-- Prove2me | Theorems.hex_ac.hex_dc.Thm_GroundTheory_PAdicHodge_awaySMulHom_comm
-- name    : GroundTheory.PAdicHodge.awaySMulHom_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:12:36.512123+00:00
-- url     : https://prove2.me/theorems/acdce201-7411-5874-862a-b2dce0909f6b
-- title:
--   PAdic Hodge: away SMul Hom comm
-- statement:
--   The PAdic Hodge construction uses the away SMul Hom comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisGalois.lean#L51-L60

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {G R : Type*} [Monoid G] [CommRing R] [MulSemiringAction G R] (t : R)
variable {t} (h : ∀ σ : G, IsUnit (algebraMap R (Localization.Away t) (σ • t)))

theorem GroundTheory.PAdicHodge.awaySMulHom_comm (f : Localization.Away t →+* Localization.Away t) (F : R →+* R)
    (hf : ∀ x, f (algebraMap R (Localization.Away t) x) = algebraMap R (Localization.Away t) (F x))
    (hF : ∀ (σ : G) x, F (σ • x) = σ • F x) (σ : G) (x : Localization.Away t) :
    f (awaySMulHom t h σ x) = awaySMulHom t h σ (f x) := by sorry
