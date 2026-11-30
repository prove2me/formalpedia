-- Prove2me | Theorems.hex_a0.hex_e6.Thm_LateralTheory_CohomologicalPurity_TubeCut_EtaleAugInj_of_openCovSieve
-- name    : LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInj_of_openCovSieve
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:09.783501+00:00
-- url     : https://prove2.me/theorems/a0e6b3ed-97e9-5a72-aeb0-529e2ba818e9
-- title:
--   Tube Cut: Etale Aug Inj of open Cov Sieve
-- statement:
--   The Tube Cut construction uses the Etale Aug Inj of open Cov Sieve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugInjPf.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugInjPf.lean#L34-L38

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInj_of_openCovSieve (hc0 : EtaleOpenCovSieve) (ha : EtaleAugInjAt) : LeafAugInj := by sorry
