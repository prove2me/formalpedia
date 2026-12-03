-- Prove2me | Theorems.hex_a0.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mix_core
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.mix_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:48:29.236853+00:00
-- url     : https://prove2.me/theorems/a0ab3c8d-92a2-41d3-9bdd-92a0fa54b12e
-- title:
--   Tor: mix core
-- statement:
--   The Tor construction uses the mix core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/MixCore.lean#L84-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/MixCore.lean#L84-L248

import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A}
set_option maxHeartbeats 4000000

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.mix_core (c : CubicalStr A L) (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hsym : L.IsSymmetric) {g n M : ℕ}
    (hM : M = g * n) (hN : Odd M) (p q f f' : A ⟶ A) [IsMonHom p] [IsMonHom q] [IsMonHom f] [IsMonHom f']
    (hpq : q ≫ p = mulA A g) (hqp : p ≫ q = mulA A g) (cp : p ≫ f' = f' ≫ p) (cq : q ≫ f' = f' ≫ q) (hr : RosatiAdj A L.L f f')
    {T : Over S} (ok : (T ⟶ A) → Prop) (hf : ∀ x, ok x → x ≫ f = 1) (hg : ∀ x, ok x → x ≫ f' = x)
    (hk : ∀ x, ok x → x ^ (M ^ 2) = 1) (hK : ∀ W : ThetaGrp A L.L ((n : ℤ) ^ 2) T, W.pt ^ (n ^ 2) = 1)
    {s : LB.Sec (LPow A L.L 1 T)} {t t₁ b : T ⟶ A} {F : LB.Sec (LPow A L.L ((M : ℤ) ^ 2) T)}
    {hh : LB.Sec (LPow A L.L ((g * n ^ 2 : ℕ) : ℤ) T)} (hb : ok b) (hbq : b ≫ q = 1) (ht : t = (b ≫ p) ^ n * t₁)
    (hF : VtOver L M ok s t F) (hH : MixedOver L p n (g * n ^ 2) ok s t₁ b hh) :
    EndPull L q ((M : ℤ) ^ 2) ((g * n ^ 2 : ℕ) : ℤ) hh F := by sorry
