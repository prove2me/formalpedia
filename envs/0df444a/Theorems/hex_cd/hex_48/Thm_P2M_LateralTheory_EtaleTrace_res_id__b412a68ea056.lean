-- Prove2me | Theorems.hex_cd.hex_48.Thm_P2M_LateralTheory_EtaleTrace_res_id__b412a68ea056
-- name    : P2M_LateralTheory_EtaleTrace_res_id__b412a68ea056
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:10.773486+00:00
-- url     : https://prove2.me/theorems/cd48aaf4-e30c-52d1-83a9-cfdf064c27b5
-- title:
--   P2 M Lateral Theory Etale Trace res id  b412a68ea056: P2 M Lateral Theory Etale Trace res id  b412a68ea056
-- statement:
--   The P2 M Lateral Theory Etale Trace res id  b412a68ea056 construction uses the P2 M Lateral Theory Etale Trace res id  b412a68ea056 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L79-L82

import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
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
open LateralTheory LateralTheory.EtaleTrace

theorem P2M_LateralTheory_EtaleTrace_res_id__b412a68ea056 {q : ℕ} {U : Scheme.{0}} (x : Sec (tw q 0) U) : Sec.res (𝟙 U) x = x := by sorry

alias «LateralTheory».«EtaleTrace».«res_id'» := P2M_LateralTheory_EtaleTrace_res_id__b412a68ea056
