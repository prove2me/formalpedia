-- Prove2me | Theorems.hex_ba.hex_4b.Thm_GlobalTheory_FlatTors_TorsExt_exists_ext_local
-- name    : GlobalTheory.FlatTors.TorsExt.exists_ext_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:38.06373+00:00
-- url     : https://prove2.me/theorems/ba4bfcd0-6712-50b9-8a85-ed7085a8cf68
-- title:
--   Tors Ext: exists ext local
-- statement:
--   The Tors Ext construction uses the exists ext local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionDescentFiniteEtaleCover.lean#L197-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionDescentFiniteEtaleCover.lean#L197-L319

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCover
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsExt
variable {R : Type} [CommRing R] [IsDomain R] {W : (Sp R).Opens} {G : Over (Sp R)} [GrpObj G] {k : ℕ}

theorem GlobalTheory.FlatTors.TorsExt.exists_ext_local [IsCommMonObj G] [IsSeparated G.hom] (hG : TorsFiniteFlat G W k) (N : Over W.toScheme)
    (hN : FinFlatEt N) (hs : Surjective N.hom) (u : genPart (overW W N) ⟶ G) (d : overW W (N ⊗ N) ⟶ G)
    (hu : u ^ k = 1) (hd : d ^ k = 1)
    (H : ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
      (a b : TF (R := R) F ⟶ genPart (overW W N)) (c : TF (R := R) F ⟶ overW W (N ⊗ N)),
      c ≫ (Over.map W.ι).map (fst N N) = a ≫ genι _ → c ≫ (Over.map W.ι).map (snd N N) = b ≫ genι _ →
      a ≫ u = (b ≫ u) * (c ≫ d))
    (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S] [Algebra R S]
    [Algebra S (FractionRing R)] [IsScalarTower R S (FractionRing R)] [IsFractionRing S (FractionRing R)]
    (j : Sp S ⟶ W.toScheme) (hj : j ≫ W.ι = spMap (algebraMap R S)) :
    ∃ (T : Scheme.{0}) (g : T ⟶ N.left) (q : T ⟶ Sp S), IsPullback g q N.hom j ∧
      ∃ (e : (genPart (overW W N)).left ⟶ T) (v : T ⟶ G.left), e ≫ g = (genι _).left ∧
        v ≫ G.hom = g ≫ (overW W N).hom ∧ e ≫ v = u.left := by sorry
