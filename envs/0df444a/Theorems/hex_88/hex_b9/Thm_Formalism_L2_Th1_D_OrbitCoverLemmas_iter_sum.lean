-- Prove2me | Theorems.hex_88.hex_b9.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_iter_sum
-- name    : Formalism.L2.Th1.D.OrbitCoverLemmas.iter_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:42:32.703918+00:00
-- url     : https://prove2.me/theorems/88b92617-acc1-548d-bba0-eab4a73c74b2
-- title:
--   Orbit Cover Lemmas: iter sum
-- statement:
--   The Orbit Cover Lemmas construction uses the iter sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/GramMatrixExists.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/GramMatrixExists.lean#L63-L68

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_81.hex_5c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_GramExists
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_55.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_GramMatrixExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 UnrOK)
open Formalism.L2.Th1.D.OrbitCoverLemmas

theorem Formalism.L2.Th1.D.OrbitCoverLemmas.iter_sum {K : Type} [Field K] (σ : K →+* K) (k : ℕ) {ι : Type} [Fintype ι] (f g : ι → K) :
    σ^[k] (∑ r, f r * g r) = ∑ r, σ^[k] (f r) * σ^[k] (g r) := by sorry
