-- Prove2me | Theorems.hex_5d.hex_8d.Thm_GlobalTheory_EtC_TwResExt_sec_map_comp
-- name    : GlobalTheory.EtC.TwResExt.sec_map_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:03:28.276661+00:00
-- url     : https://prove2.me/theorems/5d8db32f-4cdb-5998-83d9-98d803fb64dd
-- title:
--   Tw Res Ext: sec map comp
-- statement:
--   The Tw Res Ext construction uses the sec map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistResolutionMapExistsUniqueHomotopy.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistResolutionMapExistsUniqueHomotopy.lean#L14-L15

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_95.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheafStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_8f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistResolutionMapExistsUniqueHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwResExt

theorem GlobalTheory.EtC.TwResExt.sec_map_comp {R : Type} [CommRing R] {F G K : Shv R} (f : F ⟶ G) (g : G ⟶ K) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (f ≫ g) x = Sec.map g (Sec.map f x) := by sorry
