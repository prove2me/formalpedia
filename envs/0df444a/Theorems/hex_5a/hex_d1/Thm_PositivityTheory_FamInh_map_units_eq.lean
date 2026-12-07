-- Prove2me | Theorems.hex_5a.hex_d1.Thm_PositivityTheory_FamInh_map_units_eq
-- name    : PositivityTheory.FamInh.map_units_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:24.787507+00:00
-- url     : https://prove2.me/theorems/5ad102d2-d5cf-5c04-8adb-0cb60c5d490a
-- title:
--   Fam Inh: map units eq
-- statement:
--   The Fam Inh construction uses the map units eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlaceConnectedComponents/IsOpenQuotientMapArt0.lean#L129-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlaceConnectedComponents/IsOpenQuotientMapArt0.lean#L129-L148

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
import Definitions.hex_30.hex_f5.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinKer
import Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory PositivityTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}

theorem PositivityTheory.FamInh.map_units_eq (hA : IsPlaceOver A v) :
    (unitFiltrationUnits (v.adicCompletion E) 0).map ((art0 E Ω).comp (localIdele E v)) =
      (Ine (F := E) A).map (toAb E Ω) := by sorry
