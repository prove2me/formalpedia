-- Prove2me | Theorems.hex_6e.hex_ca.Thm_PositivityTheory_HtPt_Ge_frame_expand_loc
-- name    : PositivityTheory.HtPt.Ge.frame_expand_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:49:21.104161+00:00
-- url     : https://prove2.me/theorems/6eca2bd2-4f43-4507-9bb4-f66302a10885
-- title:
--   Ge: frame expand loc
-- statement:
--   The Ge construction uses the frame expand loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FrameExpandLoc.lean#L30-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FrameExpandLoc.lean#L30-L73

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_93.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoefMemDual
import Definitions.hex_18.hex_7d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FrameExpandLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct Filter
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {B : Subalgebra o Ω} {u : Ω} {hu : u ∈ B}
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.HtPt.Ge.frame_expand_loc (hu0 : u ≠ 0) (D : HTChart B Ω c p R N V) {σ : E →+* Ω} {m j k : ℕ}
    {i : Module.Dual B (D.omHT (σ.comp c.toRingHom)) →ₗ[B] (Fin N → B)}
    {bW : Basis (Fin j) B (Module.Dual B (D.omHT (σ.comp c.toRingHom)))} {bM : Basis (Fin k) B (D.omHT σ)}
    {g : Matrix (Fin N) (Fin j ⊕ Fin k) B} (hex : D.ExactMod σ m i) (hg : D.IsFrame σ m i bW bM g)
    (x : Fin N → Ω) (hx : ∀ l, x l ∈ loc B u hu) (t : Fin k → Ω) (ht : ∀ a, t a ∈ loc B u hu)
    (y : V) (hy : y ∈ locM (D.omHT σ) u hu)
    (e : ∑ l, x l • eigProj D.ρΩ σ (D.h (Pi.single l 1)) = ∑ a, t a • (bM a : V) + ((p : Ω) ^ m) • y) :
    ∃ (s : Fin j → Ω) (z : Fin N → Ω), (∀ a, s a ∈ loc B u hu) ∧ (∀ l, z l ∈ loc B u hu) ∧
      ∀ l, x l = ∑ a, (g l (Sum.inl a) : Ω) * s a + ∑ a, (g l (Sum.inr a) : Ω) * t a + (p : Ω) ^ m * z l := by sorry
