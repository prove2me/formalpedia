-- Prove2me | Theorems.hex_b1.hex_95.Thm_LateralTheory_EtaleFoundations_etaleSimplicialScheme_cocycle_vanishing_at_id_isCoboundary_of_evaluati
-- name    : LateralTheory.EtaleFoundations.etaleSimplicialScheme_cocycle_vanishing_at_id_isCoboundary_of_evaluati
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:08.702304+00:00
-- url     : https://prove2.me/theorems/b195a10f-c535-5a1a-86f4-9f7cf27ff219
-- title:
--   Etale Foundations: etale Simplicial Scheme cocycle vanishing at id is Coboundary of evaluati
-- statement:
--   The Etale Foundations construction uses the etale Simplicial Scheme cocycle vanishing at id is Coboundary of evaluati property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou.lean#L46-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou.lean#L46-L111

import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_b4.hex_4a.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etaleSimplicialScheme_cocycle_vanishing_at_id_isCoboundary_of_evaluati (hmk : EtaleSimplicialCochainExistsFromNaturalSections) (hdl : EtaleSimplicialCochainEvaluationDifferentialFormula)
    (hb : EtaleSimplicialCochainEvaluationProperties) : EtaleSimplicialSchemeCocycleVanishingAtIdIsCoboundary := by sorry
