-- Prove2me | Theorems.hex_c7.hex_dd.Thm_GlobalTheory_BCChar_adicCompletionMap_comp_adicCompletionMap
-- name    : GlobalTheory.BCChar.adicCompletionMap_comp_adicCompletionMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:28:56.991981+00:00
-- url     : https://prove2.me/theorems/c7ddef51-4ec1-54fb-8634-e5409bff7655
-- title:
--   BCChar: adic Completion Map comp adic Completion Map
-- statement:
--   The BCChar construction uses the adic Completion Map comp adic Completion Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationTowerCompatible.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationTowerCompatible.lean#L11-L25

import Mathlib
import Definitions.hex_9a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothCharCompNormU
import Definitions.hex_6a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationTowerCompatible
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.BCChar
open scoped GroundTheory.Global.AdicLiesOver

theorem GlobalTheory.BCChar.adicCompletionMap_comp_adicCompletionMap {K M L : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 M))
    (w : HeightOneSpectrum (𝓞 L)) [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal]
    [w.asIdeal.LiesOver v.asIdeal] :
    (GroundTheory.Global.adicCompletionMap u w).comp (GroundTheory.Global.adicCompletionMap v u) =
      GroundTheory.Global.adicCompletionMap v w := by sorry
