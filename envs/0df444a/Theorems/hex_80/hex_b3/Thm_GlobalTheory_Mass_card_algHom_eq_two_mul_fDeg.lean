-- Prove2me | Theorems.hex_80.hex_b3.Thm_GlobalTheory_Mass_card_algHom_eq_two_mul_fDeg
-- name    : GlobalTheory.Mass.card_algHom_eq_two_mul_fDeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T07:41:38.055826+00:00
-- url     : https://prove2.me/theorems/80b3c2a2-aefe-48f9-b616-e878f04e7289
-- title:
--   Mass: card alg Hom eq two mul f Deg
-- statement:
--   The Mass construction uses the card alg Hom eq two mul f Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardShortVectorsLe.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardShortVectorsLe.lean#L20-L25

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_d4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardShortVectorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass

theorem GlobalTheory.Mass.card_algHom_eq_two_mul_fDeg {K : Type} [Field K] [NumberField K] (hK : IsTotallyComplex K) :
    Module.finrank ℚ K = 2 * fDeg K := by sorry
