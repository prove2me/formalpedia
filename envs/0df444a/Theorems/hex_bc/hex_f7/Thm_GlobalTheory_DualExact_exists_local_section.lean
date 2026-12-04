-- Prove2me | Theorems.hex_bc.hex_f7.Thm_GlobalTheory_DualExact_exists_local_section
-- name    : GlobalTheory.DualExact.exists_local_section
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:06:51.550281+00:00
-- url     : https://prove2.me/theorems/bcf7b9ba-4958-5833-9775-c8623aa6641e
-- title:
--   Dual Exact: exists local section
-- statement:
--   The Dual Exact construction uses the exists local section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSection.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSection.lean#L16-L40

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory.QCoh (appLinear appLinear_apply)
open GlobalTheory GlobalTheory.DualExact
variable {X : Scheme.{0}}

theorem GlobalTheory.DualExact.exists_local_section {F G : X.Modules} (φ : F ⟶ G) [Epi φ] {s : ℕ} (hG : IsVB G s)
    {V : X.Opens} {x : X} (hx : x ∈ V) :
    ∃ (U : X.Opens), U ≤ V ∧ x ∈ U ∧
      ∃ σ : ∀ W : X.Opens, W ≤ U → (Γ(G, W) →ₗ[Γ(X, W)] Γ(F, W)),
        (∀ (W W' : X.Opens) (h : W ≤ U) (h' : W' ≤ W) (t : Γ(G, W)),
          σ W' (h'.trans h) (resM G h' t) = resM F h' (σ W h t)) ∧
        ∀ (W : X.Opens) (h : W ≤ U) (t : Γ(G, W)), φ.app W (σ W h t) = t := by sorry
