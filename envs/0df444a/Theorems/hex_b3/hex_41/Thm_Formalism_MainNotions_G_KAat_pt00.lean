-- Prove2me | Theorems.hex_b3.hex_41.Thm_Formalism_MainNotions_G_KAat_pt00
-- name    : Formalism.MainNotions.G.KAat.pt00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:48:51.194899+00:00
-- url     : https://prove2.me/theorems/b341cdb8-dabf-5c55-b6a6-3ed65f460862
-- title:
--   KAat: pt00
-- statement:
--   The KAat construction uses the pt00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/LocalClassDataOfTrivialStabilizers.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/LocalClassDataOfTrivialStabilizers.lean#L179-L187

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)}
  {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {cl : Type} {stab : cl → Type} [∀ c, Group (stab c)]
  {lat : cl → Submodule (𝓞 D.host.E) (Fin (D.R.N 0) → D.host.E)}
  {K0 : LevelChart D T bad 0 (Nat.zero_le _) stab lat} {A0 : LocAt D.host.F D.host.E (D.R.N 0) (D.gat u w h)}

theorem Formalism.MainNotions.G.KAat.pt00 (H : OneHyp K0.lev A0 K0.y) (a : (D.gat u w h).comp) (L : (D.gat u w h).P.Tup)
    (g : ∀ v, GL (Fin ((D.gat u w h).P.m + 1)) ((D.gat u w h).P.Qq v))
    (hL : ∀ v, L v = colSpan ((D.gat u w h).P.W v) (g v : Matrix (Fin ((D.gat u w h).P.m + 1)) (Fin ((D.gat u w h).P.m + 1))
      ((D.gat u w h).P.Qq v)))
    (x : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (hx : A0.IsPt a g x.1) :
    rationalElementZero H a L ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) ∧
    ∃ κ : K0.lev.U, x.1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (rationalElementZero H a L) *
      (K0.y (levelZeroClass H a L)).1 * κ.1 := by sorry
