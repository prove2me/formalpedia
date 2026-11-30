-- Prove2me | Theorems.hex_7a.hex_6c.Thm_P2M_Formalism_MainNotions_BridgeLemma__isLattice_gmap_of_flag_isometry_f6160ccde7f4
-- name    : P2M_Formalism_MainNotions_BridgeLemma__isLattice_gmap_of_flag_isometry_f6160ccde7f4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:00:00.181538+00:00
-- url     : https://prove2.me/theorems/7a6c935b-1057-5307-be0a-e17ab3daa3d6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  is Lattice gmap of flag isometry f6160ccde7f4: P2 M Formalism Main Notions Bridge Lemma  is Lattice gmap of flag isometry f6160ccde7f4
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  is Lattice gmap of flag isometry f6160ccde7f4 construction uses the P2 M Formalism Main Notions Bridge Lemma  is Lattice gmap of flag isometry f6160ccde7f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L27-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L27-L100

import Definitions.hex_80.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExtendByIdentitySymmFixOrth
import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem P2M_Formalism_MainNotions_BridgeLemma__isLattice_gmap_of_flag_isometry_f6160ccde7f4 {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hσ : σ ∈ isom (VS D).hT) (hX : ∀ x ∈ F0.X, σ.symm x = x) (hz : σ.symm F0.z = F0.z) (Λ : LatV D)
    (hΛ : IsRowLat D F0 Λ) :
    IsRowLat D F0 (gmap σ Λ) ∧ Lsub (gmap σ Λ) (lf D F0) = gmap σ (Lsub Λ (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«isLattice_gmap_of_flag_isometry» := P2M_Formalism_MainNotions_BridgeLemma__isLattice_gmap_of_flag_isometry_f6160ccde7f4
