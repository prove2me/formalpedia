-- Prove2me | Theorems.hex_96.hex_66.Thm_GlobalTheory_HodgeCoh_cohOn_pull_congr
-- name    : GlobalTheory.HodgeCoh.cohOn_pull_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:45.279362+00:00
-- url     : https://prove2.me/theorems/96661822-0b00-52b5-aa8f-11d60aeddcb5
-- title:
--   Hodge Coh: coh On pull congr
-- statement:
--   The Hodge Coh construction uses the coh On pull congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L174-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L174-L186

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem GlobalTheory.HodgeCoh.cohOn_pull_congr {X Y : Scheme.{0}} {R : Type} [CommRing R] [Algebra R Γ(X, ⊤)]
    [Algebra R Γ(Y, ⊤)] {a b : Y ⟶ X} (e : a = b)
    (ha : ∀ r, a.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) (RingHom.id R r))
    (hb : ∀ r, b.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) (RingHom.id R r))
    {F : X.Modules} {G : Y.Modules} (φ : F ⟶ (Scheme.Modules.pushforward a).obj G)
    {V : X.Opens} {W : Y.Opens} (h : W ≤ a ⁻¹ᵁ V) (h' : W ≤ b ⁻¹ᵁ V) (n : ℕ) (x : cohOn F V n) :
    cohOn.pull ha φ h n x =
      cohOn.pull hb (φ ≫ (Scheme.Modules.pushforwardCongr e).hom.app G) h' n x := by sorry
