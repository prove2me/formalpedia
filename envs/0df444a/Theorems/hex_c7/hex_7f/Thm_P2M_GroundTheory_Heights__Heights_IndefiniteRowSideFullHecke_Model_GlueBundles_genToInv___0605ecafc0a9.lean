-- Prove2me | Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_genToInv___0605ecafc0a9
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_genToInv___0605ecafc0a9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:55.132319+00:00
-- url     : https://prove2.me/theorems/c77f08df-4b59-505d-8763-d38238e05324
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles gen To Inv   0605ecafc0a9: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles g
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles gen To Inv   0605ecafc0a9 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles gen To Inv   0605ecafc0a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L204-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L204-L207

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable (X : Scheme.{0}) (S : Finset Nat.Primes)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_genToInv___0605ecafc0a9 : GlueBundles.genToInv X S ≫ (invOpen X (primeProd S)).ι = genTo X := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueBundles».«genToInv_ι» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_genToInv___0605ecafc0a9
