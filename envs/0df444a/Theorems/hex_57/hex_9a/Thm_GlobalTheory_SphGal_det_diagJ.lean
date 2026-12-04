-- Prove2me | Theorems.hex_57.hex_9a.Thm_GlobalTheory_SphGal_det_diagJ
-- name    : GlobalTheory.SphGal.det_diagJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:33:55.848394+00:00
-- url     : https://prove2.me/theorems/579a4382-cc31-5ce1-9779-d08688a4e598
-- title:
--   Sph Gal: det diag J
-- statement:
--   The Sph Gal construction uses the det diag J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SatakeParametersOfTwist.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SatakeParametersOfTwist.lean#L35-L37

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.SphGal
open GlobalTheory.LFun GlobalTheory.PRep
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {m : ℕ}

theorem GlobalTheory.SphGal.det_diagJ {L : Type} [Field L] (ϖ : L) {j : ℕ} (hj : j ≤ m) : (diagJ m ϖ j).det = ϖ ^ j := by sorry
