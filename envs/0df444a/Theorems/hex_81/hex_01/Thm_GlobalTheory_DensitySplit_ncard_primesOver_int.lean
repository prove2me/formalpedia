-- Prove2me | Theorems.hex_81.hex_01.Thm_GlobalTheory_DensitySplit_ncard_primesOver_int
-- name    : GlobalTheory.DensitySplit.ncard_primesOver_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:34:40.08397+00:00
-- url     : https://prove2.me/theorems/8101dbc5-da2b-520e-850c-2614f4abb901
-- title:
--   Density Split: ncard primes Over int
-- statement:
--   The Density Split construction uses the ncard primes Over int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullySplitPrimesDensityOne.lean#L34-L47

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_08.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.DensitySplit
open Filter Topology Set GroundTheory.Global

theorem GlobalTheory.DensitySplit.ncard_primesOver_int {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    (hw : SplitsCompletely E (w.under (𝓞 ℚ))) :
    ((w.asIdeal.under ℤ).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by sorry
