-- Prove2me | Theorems.hex_b2.hex_dc.Thm_P2M_LateralTheory_E_inclPf_precomp_surjective__43ee76447566
-- name    : P2M_LateralTheory_E_inclPf_precomp_surjective__43ee76447566
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:38.013312+00:00
-- url     : https://prove2.me/theorems/b2dcf3d9-080b-5c5f-8680-e01e16510404
-- title:
--   P2 M Lateral Theory E incl Pf precomp surjective  43ee76447566: P2 M Lateral Theory E incl Pf precomp surjective  43ee76447566
-- statement:
--   The P2 M Lateral Theory E incl Pf precomp surjective  43ee76447566 construction uses the P2 M Lateral Theory E incl Pf precomp surjective  43ee76447566 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L87-L95

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_44.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_inclPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.inclPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {A B I : CochainComplex C ℤ} (φ : A ⟶ B) (M : ℤ)

theorem P2M_LateralTheory_E_inclPf_precomp_surjective__43ee76447566 (hiso : ∀ p, M ≤ p → IsIso (φ.f p)) (hz : ∀ p, p < M → IsZero (A.X p)) (m : ℤ) :
    Function.Surjective (P (I := I) φ m) := by sorry

alias «LateralTheory».«E».«inclPf».«precomp_surjective₂» := P2M_LateralTheory_E_inclPf_precomp_surjective__43ee76447566
