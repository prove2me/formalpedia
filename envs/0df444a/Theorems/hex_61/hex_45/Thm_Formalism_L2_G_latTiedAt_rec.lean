-- Prove2me | Theorems.hex_61.hex_45.Thm_Formalism_L2_G_latTiedAt_rec
-- name    : Formalism.L2.G.latTiedAt_rec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:19:33.135208+00:00
-- url     : https://prove2.me/theorems/61453b12-1dd8-581b-94f8-02dd1f962d38
-- title:
--   G: lat Tied At rec
-- statement:
--   The G construction uses the lat Tied At rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/TauTopPlacesIff.lean#L50-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/TauTopPlacesIff.lean#L50-L116

import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
import Definitions.hex_09.hex_86.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_InstRecFillG
import Definitions.hex_22.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_GatRecStepFrob
import Definitions.hex_25.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_TauTopPlacesIff
import Theorems.hex_8f.hex_42.Thm_Formalism_L2_G_cloudBound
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.L2.G.latTiedAt_rec {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (K : Consts) (Ce : ℝ) (u : D.what₂.Word)
    (hc : IsResidueClassZero D p) (hS : HidaSetting p (orderOf (zH D.R.toFrame (hP D p))) W Qq O Kf ι σ j w) (r : ℕ) (hr : r = rRec L p)
    (Lc : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
    (I : LocId Lc p (nOrb (zH D.R.toFrame (hP D p))) W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ Lc p →* Oˣ)
    (y : compL Lc p → UPts D.sp.cm.sig D.sp.gram0 (Formalism.L2.Herm.Af D.host.F)) (e : ℕ) :
    LatticeCompatibleAt (instRec L K Ce) (gatRec D u (D.R.iota (hP D p)) hS r Lc I ψ y e)
      (gatRec_pos D u (D.R.iota (hP D p)) hS r Lc I ψ y e) (vOfH D.R.toFrame (hP D p))
      (fillsRec D u (D.R.iota (hP D p)) hS r Lc I ψ y e (cRec L) (cloudBound L P u)) := by sorry
