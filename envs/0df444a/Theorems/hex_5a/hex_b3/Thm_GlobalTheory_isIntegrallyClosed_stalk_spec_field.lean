-- Prove2me | Theorems.hex_5a.hex_b3.Thm_GlobalTheory_isIntegrallyClosed_stalk_spec_field
-- name    : GlobalTheory.isIntegrallyClosed_stalk_spec_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:28.280148+00:00
-- url     : https://prove2.me/theorems/5ab38df0-a20d-5c3e-a4ed-8605d133abe0
-- title:
--   Global Theory: is Integrally Closed stalk spec field
-- statement:
--   The Global Theory construction uses the is Integrally Closed stalk spec field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormal.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormal.lean#L19-L27

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.isIntegrallyClosed_stalk_spec_field (K : Type) [Field K] (x : Spec (.of K)) :
    IsIntegrallyClosed ((Spec (.of K)).presheaf.stalk x) := by sorry
