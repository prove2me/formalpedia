-- Prove2me | Theorems.hex_6a.hex_e5.Thm_LateralTheory_EtaleTrace_StepPf_jet_sub
-- name    : LateralTheory.EtaleTrace.StepPf.jet_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:30:43.491583+00:00
-- url     : https://prove2.me/theorems/6ae55fa9-e081-5a50-8a91-c3330f15a693
-- title:
--   Step Pf: jet sub
-- statement:
--   The Step Pf construction uses the jet sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/StepPf.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/StepPf.lean#L19-L24

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_8a.hex_1f.Def_Development_EtaleCohomology_EtaleTrace_StepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.StepPf

theorem LateralTheory.EtaleTrace.StepPf.jet_sub {k K : Type} [Field k] [Field K] [Algebra k K] (a b : K) (c : k) :
    ((a - algebraMap k K c * b), KaehlerDifferential.D k K (a - algebraMap k K c * b)) =
      (a, KaehlerDifferential.D k K a) - (algebraMap k K c) • (b, KaehlerDifferential.D k K b) := by sorry
