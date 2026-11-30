-- Prove2me | Theorems.hex_54.hex_1f.Thm_LateralTheory_EtaleTrace_Cov_jetIndep_pderiv
-- name    : LateralTheory.EtaleTrace.Cov.jetIndep_pderiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:31:27.589223+00:00
-- url     : https://prove2.me/theorems/541f3f77-0dad-5b25-8479-5070ef9f36cf
-- title:
--   Cov: jet Indep pderiv
-- statement:
--   The Cov construction uses the jet Indep pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean#L22-L34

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

theorem LateralTheory.EtaleTrace.Cov.jetIndep_pderiv {n : ℕ} (w : Fin n → K) (hw : LinearIndependent K (jet k w)) {m : ℕ}
    (F : MvPolynomial (Fin n) k) (hF : F.IsHomogeneous m) (h0 : aeval w F = 0) (j : Fin n) :
    aeval w (pderiv j F) = 0 := by sorry
