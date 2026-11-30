-- Prove2me | Theorems.hex_55.hex_9e.Thm_P2M_Formalism_MainNotions_BridgeLemma__Lsub_gmap_of_isometry_08ae8753fc0b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__Lsub_gmap_of_isometry_08ae8753fc0b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:36:46.108811+00:00
-- url     : https://prove2.me/theorems/559e7f64-7506-594f-90ab-53c1983020fe
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  Lsub gmap of isometry 08ae8753fc0b: P2 M Formalism Main Notions Bridge Lemma  Lsub gmap of isometry 08ae8753fc0b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  Lsub gmap of isometry 08ae8753fc0b construction uses the P2 M Formalism Main Notions Bridge Lemma  Lsub gmap of isometry 08ae8753fc0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LiftsConjugateUnderStabilizer.lean#L40-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LiftsConjugateUnderStabilizer.lean#L40-L72

import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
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
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__Lsub_gmap_of_isometry_08ae8753fc0b {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hσ : σ ∈ isom (VS D).hT) (hX : F0.X.map (σ : (VS D).V →ₗ[D.host.E] (VS D).V) = F0.X) (Λ : LatV D) :
    Lsub (gmap σ Λ) (lf D F0) = gmap σ (Lsub Λ (lf D F0)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«Lsub_gmap_of_isometry» := P2M_Formalism_MainNotions_BridgeLemma__Lsub_gmap_of_isometry_08ae8753fc0b
