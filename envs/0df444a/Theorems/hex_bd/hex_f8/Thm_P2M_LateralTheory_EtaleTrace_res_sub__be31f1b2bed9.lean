-- Prove2me | Theorems.hex_bd.hex_f8.Thm_P2M_LateralTheory_EtaleTrace_res_sub__be31f1b2bed9
-- name    : P2M_LateralTheory_EtaleTrace_res_sub__be31f1b2bed9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:10.616583+00:00
-- url     : https://prove2.me/theorems/bdf8ceb2-fde6-550b-a33c-55065efb0fa2
-- title:
--   P2 M Lateral Theory Etale Trace res sub  be31f1b2bed9: P2 M Lateral Theory Etale Trace res sub  be31f1b2bed9
-- statement:
--   The P2 M Lateral Theory Etale Trace res sub  be31f1b2bed9 construction uses the P2 M Lateral Theory Etale Trace res sub  be31f1b2bed9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TateTwistSectionConstantOnPointsOfTwLocPtCov.lean#L84-L85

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

theorem P2M_LateralTheory_EtaleTrace_res_sub__be31f1b2bed9 {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (a b : Sec (tw q 0) U) :
    Sec.res g (a - b) = Sec.res g a - Sec.res g b := by sorry

alias «LateralTheory».«EtaleTrace».«res_sub'» := P2M_LateralTheory_EtaleTrace_res_sub__be31f1b2bed9
