-- Prove2me | Theorems.hex_76.hex_e0.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_corrected_hypothesis_W_consequences
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.corrected_hypothesis_W_consequences
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:42.272799+00:00
-- url     : https://prove2.me/theorems/76e01000-0eab-5a77-82b7-27d294b80d8f
-- title:
--   Torsion Bound Cyclotomic: corrected hypothesis W consequences
-- statement:
--   The Torsion Bound Cyclotomic construction uses the corrected hypothesis W consequences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/CorrectedHypothesisWConsequences.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/CorrectedHypothesisWConsequences.lean#L32-L33

import Definitions.hex_c5.hex_42.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FiltPow
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_b7.hex_4a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InjectivityPassesToCompletion
import Definitions.hex_d5.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CycLen
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_12.hex_77.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_GeomFact
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.corrected_hypothesis_W_consequences : StatHypWComm ∧ StatWSandwich' ∧ StatWFix ∧ StatWCocycle ∧ StatWGam ∧ StatWUm ∧ StatWEnd := by sorry
