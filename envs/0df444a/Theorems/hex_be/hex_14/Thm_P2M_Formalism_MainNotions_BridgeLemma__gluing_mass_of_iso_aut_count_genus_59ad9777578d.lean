-- Prove2me | Theorems.hex_be.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_iso_aut_count_genus_59ad9777578d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_iso_aut_count_genus_59ad9777578d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:11.842474+00:00
-- url     : https://prove2.me/theorems/be1499e9-4a64-5c05-b4d7-38569033c733
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gluing mass of iso aut count genus 59ad9777578d: P2 M Formalism Main Notions Bridge Lemma  gluing mass of iso aut count genus 59ad9777578d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gluing mass of iso aut count genus 59ad9777578d construction uses the P2 M Formalism Main Notions Bridge Lemma  gluing mass of iso aut count genus 59ad9777578d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfIsoAutCountGenus.lean#L134-L138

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
variable (D)

theorem P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_iso_aut_count_genus_59ad9777578d (u : D.what₂.Word) (hpos : IsPosDef (D.sp.X 0).hT)
    (hlat : ForPrimeFlagLattice D u fun F0 Λ => Submodule.IsLattice D.host.E (L0X D Λ (lf D F0)))
    (h1 : LatticeClassesIff D u) (h2 : CardAutEqCardIsometryStabilizer D u) (h4 : GluingCount D u)
    (h5 : OrthLatticesOneGenus D u) : WordRowsGluing D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gluing_mass_of_iso_aut_count_genus» := P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_iso_aut_count_genus_59ad9777578d
