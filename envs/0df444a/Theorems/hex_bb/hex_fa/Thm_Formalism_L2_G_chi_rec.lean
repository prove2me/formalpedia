-- Prove2me | Theorems.hex_bb.hex_fa.Thm_Formalism_L2_G_chi_rec
-- name    : Formalism.L2.G.chi_rec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:15:13.688245+00:00
-- url     : https://prove2.me/theorems/bbfaa846-88c1-55bc-b58c-44635c2d5280
-- title:
--   G: chi rec
-- statement:
--   The G construction uses the chi rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePsi.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePsi.lean#L35-L61

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_f1.hex_9d.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
set_option maxHeartbeats 4000000

theorem Formalism.L2.G.chi_rec (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E)
    (e : D.what₂.LL →+* (D.gat u w hg).Kf)
    (L : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u)) (hL : X.lev0 u = L)
    (ψ : Formalism.L2.Herm.awayFrom₂ L (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ)
    (hχ : ∀ i (γ : ((D.gat u w hg).lev i).Γ) (a : Formalism.L2.Herm.awayFrom₂ L (D.what₂.places.resChar w)),
      a.1 = (((X.g u w hg).yG i).1)⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
        ((X.g u w hg).gamI i γ).1 * ((X.g u w hg).yG i).1 → ((D.gat u w hg).lev i).χ γ = ψ a)
    (hψ : PsiTied ((T u).cls0).lev L (D.what₂.places.resChar w) (rank_eq_first_level D.R) D.what₂.embLL e ψ)
    (i : (D.gat u w hg).comp) (γ : ((D.gat u w hg).lev i).Γ) (κ : ((T u).cls0).lev.U)
    (hκ : (locAt X u w hg B).IsAway i γ κ.1) :
    ∃ r : D.what₂.LL, D.what₂.embLL r = (((T u).cls0).lev.chi κ : ℂ) ∧
      algebraMap (D.gat u w hg).O (D.gat u w hg).Kf (((D.gat u w hg).lev i).χ γ : (D.gat u w hg).O) * e r = 1 := by sorry
