-- Prove2me | Theorems.hex_8b.hex_e3.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_and_number_c7ce373a4c53
-- name    : P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_and_number_c7ce373a4c53
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:00:36.773906+00:00
-- url     : https://prove2.me/theorems/8be3ee3f-5129-5d9d-9ca5-58508e00890d
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift and number c7ce373a4c53: P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift and number c7ce373a4c53
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift and number c7ce373a4c53 construction uses the P2 M Formalism Main Notions Bridge Lemma  gluing mass of lift and number c7ce373a4c53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/AutomorphismsOfLiftTransitivity.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/AutomorphismsOfLiftTransitivity.lean#L76-L79

import Definitions.hex_a7.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FlagStabilizerMemIsotropic
import Definitions.hex_05.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_AutomorphismsOfLiftTransitivity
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
variable (D : D7) (u : D.what₂.Word)

theorem P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_and_number_c7ce373a4c53 (hpos : IsPosDef (D.sp.X 0).hT)
    (hlat : ForPrimeFlagLattice D u fun F0 Λ => Submodule.IsLattice D.host.E (L0X D Λ (lf D F0)))
    (hL : LiftsConjugateUnderStabilizer D u) (h4 : GluingNumber D u) (h5 : OrthLatticesOneGenus D u) : WordRowsGluing D u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«gluing_mass_of_lift_and_number» := P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_and_number_c7ce373a4c53
