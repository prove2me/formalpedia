-- Prove2me | Theorems.hex_7e.hex_ab.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_dvd_of_prim
-- name    : Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.dvd_of_prim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:25:02.358667+00:00
-- url     : https://prove2.me/theorems/7eabc590-bde4-5043-978c-01c715ed3b7e
-- title:
--   Gram Frame Multiplicativity Lemmas: dvd of prim
-- statement:
--   The Gram Frame Multiplicativity Lemmas construction uses the dvd of prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MulRing.lean#L63-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MulRing.lean#L63-L76

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas

theorem Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.dvd_of_prim {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) (y : ℤ)
    (hb : (a : ℤ) ∣ y * b) (hc : (a : ℤ) ∣ y * c) : (a : ℤ) ∣ y := by sorry
