-- Prove2me | Theorems.hex_88.hex_33.Thm_Formalism_L2_Geo_Def_G1_crdLat_mem
-- name    : Formalism.L2.Geo.Def.G1.crdLat_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:34.169043+00:00
-- url     : https://prove2.me/theorems/88339763-b104-4b46-8750-f22c9bf4de8e
-- title:
--   G1: crd Lat mem
-- statement:
--   The G1 construction uses the crd Lat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/ExistsFrameOfSig.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/ExistsFrameOfSig.lean#L56-L62

import Definitions.hex_14.hex_af.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GlobLatUnimod
import Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_be.hex_63.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ExistsFrameOfSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.HN
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def Formalism.L2.Geo.Def.G1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open Formalism.L2.Herm

theorem Formalism.L2.Geo.Def.G1.crdLat_mem (S : HSpace E) (L : Submodule (𝓞 E) S.V) (x : S.V) : crd S x ∈ crdLat S L ↔ x ∈ L := by sorry
