-- Prove2me | Theorems.hex_9c.hex_0e.Thm_P2M_GlobalTheory_ContraPair_Model_det_map__a38a68f40ee9
-- name    : P2M_GlobalTheory_ContraPair_Model_det_map__a38a68f40ee9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:09.222608+00:00
-- url     : https://prove2.me/theorems/9c0eacef-1b3e-550d-b880-e244a76fc2b7
-- title:
--   P2 M Global Theory Contra Pair Model det map  a38a68f40ee9: P2 M Global Theory Contra Pair Model det map  a38a68f40ee9
-- statement:
--   The P2 M Global Theory Contra Pair Model det map  a38a68f40ee9 construction uses the P2 M Global Theory Contra Pair Model det map  a38a68f40ee9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L108-L113

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem P2M_GlobalTheory_ContraPair_Model_det_map__a38a68f40ee9 {R S : Type} [CommRing R] [CommRing S] (c : R →+* S) (k : GL (Fin a) R) :
    GeneralLinearGroup.det (GeneralLinearGroup.map c k) = Units.map c.toMonoidHom (GeneralLinearGroup.det k) := by sorry

alias «GlobalTheory».«ContraPair».«Model».«det_map'» := P2M_GlobalTheory_ContraPair_Model_det_map__a38a68f40ee9
