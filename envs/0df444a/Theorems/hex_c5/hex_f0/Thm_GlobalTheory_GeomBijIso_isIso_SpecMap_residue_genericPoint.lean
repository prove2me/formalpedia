-- Prove2me | Theorems.hex_c5.hex_f0.Thm_GlobalTheory_GeomBijIso_isIso_SpecMap_residue_genericPoint
-- name    : GlobalTheory.GeomBijIso.isIso_SpecMap_residue_genericPoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:18.500234+00:00
-- url     : https://prove2.me/theorems/c5f0fe81-d7be-45a2-9e2f-ce2280a1e218
-- title:
--   Geom Bij Iso: is Iso Spec Map residue generic Point
-- statement:
--   The Geom Bij Iso construction uses the is Iso Spec Map residue generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L50-L55

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso

theorem GlobalTheory.GeomBijIso.isIso_SpecMap_residue_genericPoint (T : Scheme.{0}) [IsIntegral T] :
    IsIso (Spec.map (T.residue (genericPoint T))) := by sorry
