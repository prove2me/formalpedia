-- Prove2me | Theorems.hex_8e.hex_39.Thm_GlobalTheory_KeyEven_keyTrait_of_keyTraitU
-- name    : GlobalTheory.KeyEven.keyTrait_of_keyTraitU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:37:52.279203+00:00
-- url     : https://prove2.me/theorems/8e391691-f053-5080-beab-32cdf791cdc2
-- title:
--   Key Even: key Trait of key Trait U
-- statement:
--   The Key Even construction uses the key Trait of key Trait U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitTraitsOfUniformisedTraits.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValueUnitTraitsOfUniformisedTraits.lean#L40-L63

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledIsoPreservingRigidificationStatement
import Definitions.hex_13.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTransportAlongGeneratingIsoStatement
import Definitions.hex_4a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoCancelPulledBundlesGermsStatement
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMapsSecPullOfPointwiseGermsStatement
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoPreservesRigidificationAtOriginStatement
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_f8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValueUnitTraitsOfUniformisedTraits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.KeyEven

theorem GlobalTheory.KeyEven.keyTrait_of_keyTraitU : ∀ κ : Rule, KeyTraitU κ → KeyTrait κ := by sorry
