-- Prove2me | Theorems.hex_69.hex_de.Thm_LateralTheory_EtaleTrace_Cov_jetIndep_chain
-- name    : LateralTheory.EtaleTrace.Cov.jetIndep_chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:31:33.788659+00:00
-- url     : https://prove2.me/theorems/69de3b63-b764-591f-bb8a-5adb8dc8d388
-- title:
--   Cov: jet Indep chain
-- statement:
--   The Cov construction uses the jet Indep chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean#L10-L20

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_e4.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_JetIndepPf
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
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem LateralTheory.EtaleTrace.Cov.jetIndep_chain {n : ℕ} (w : Fin n → K) (F : MvPolynomial (Fin n) k) :
    KaehlerDifferential.D k K (aeval w F) =
      ∑ j, aeval w (pderiv j F) • KaehlerDifferential.D k K (w j) := by sorry
