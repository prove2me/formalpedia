-- Prove2me | Theorems.hex_ac.hex_1e.Thm_Formalism_L2_G_TwTie0_class_local_of_eq
-- name    : Formalism.L2.G.TwTie0.class_local_of_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:09:37.918095+00:00
-- url     : https://prove2.me/theorems/ac1eb317-94cb-533a-9295-441bd858052a
-- title:
--   Tw Tie0: class local of eq
-- statement:
--   The Tw Tie0 construction uses the class local of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ClassLocalOfEq.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ClassLocalOfEq.lean#L42-L60

import Definitions.hex_15.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_LatticeMultiplicityLemmas_LatticeMultiplicityCheck_Retype
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_3a.hex_42.Def_Formalism_LocalToGlobal_GroupLattices_ClassLocalOfEq
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_56.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dom
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.TwTie0
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.TwTie0.class_local_of_eq (D : D7) (H : LevelData D) (u : D.what₂.Word) {p : ℕ} {X : Type} (e : (D.mem u).C.cls 0 ≃ X)
    {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {n' : ℕ} {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w0 : O}
    (hS : Formalism.MainNotions.G.HidaSetting p n' W Qq O Kf ι σ j w0) (nV r m : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = D.R.k)
    (I : LocId (H u) p nV W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ (H u) p →* Oˣ) (e' : ℕ) (hH : Cmp.HypAtP I)
    (G : GAtP p) (hG : G = gatOfLevelP (H u) hS nV r lam0 dom hk I ψ e') : Nonempty (LocalClassData G X) := by sorry
