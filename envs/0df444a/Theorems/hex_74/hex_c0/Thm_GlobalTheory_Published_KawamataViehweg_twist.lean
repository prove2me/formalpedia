-- Prove2me | Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
-- name    : GlobalTheory.Published.KawamataViehweg.twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:53:26.297484+00:00
-- url     : https://prove2.me/theorems/74c02192-a19e-5452-bd8f-a310c96252d0
-- title:
--   Kawamata Viehweg: twist
-- statement:
--   The Kawamata Viehweg construction uses the twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/KawamataViehweg.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/KawamataViehweg.lean#L32-L41

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.KawamataViehweg.twist (h : KawamataViehweg) {k : Type} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] [IsIntegral X] {p : X ⟶ Sp k}
    (hp : ∀ r, algebraMap k Γ(X, ⊤) r = p.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    {D : ℕ} [SmoothOfRelativeDimension D p] (hX : IsProjOver p) (K : CanonLB p D) {N M : LB X}
    (h₁ : IsNef k N) (h₂ : IsBig k N) (hM : M.IsLB)
    (e : cls M hM = cls K.bundle K.isLB + cls N h₁.isLB) {q : ℕ} (hq : 0 < q) :
    Subsingleton (coh (twist (structureModule X) M) q) := by sorry
