-- Prove2me | Theorems.hex_ba.hex_25.Thm_GroundTheory_Global_ideleModule_finiteEmbedding_of_uniformizer
-- name    : GroundTheory.Global.ideleModule_finiteEmbedding_of_uniformizer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:34:33.901735+00:00
-- url     : https://prove2.me/theorems/ba25312b-f504-5e7a-bcc9-ef68091d5dff
-- title:
--   Global: idele Module finite Embedding of uniformizer
-- statement:
--   The Global construction uses the idele Module finite Embedding of uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingPrimes.lean#L26-L29

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology Filter
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.ideleModule_finiteEmbedding_of_uniformizer {v : HeightOneSpectrum (𝓞 K)}
    {π : (v.adicCompletion K)ˣ} (hπ : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    (ideleModule K (finiteEmbedding v π) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by sorry
