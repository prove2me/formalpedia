-- Prove2me | Theorems.hex_72.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_ColOpen_vandN_hcSeq_eq
-- name    : Formalism.L2.GlobalTheoryTheory.ColOpen.vandN_hcSeq_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:58:44.749804+00:00
-- url     : https://prove2.me/theorems/72bded3d-8937-5cf9-aa46-f118efd16172
-- title:
--   Col Open: vand N hc Seq eq
-- statement:
--   The Col Open construction uses the vand N hc Seq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VandNHcSeqEq.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VandNHcSeqEq.lean#L46-L48

import Definitions.hex_b6.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_CloudNonneg
import Mathlib
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
import Definitions.hex_71.hex_a0.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_WeightShiftProduct
import Definitions.hex_fc.hex_95.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_LogRatioLowerBoundOfLogVandermondeGap
import Definitions.hex_94.hex_e4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_IndicatorValueMemUnitInterval
import Definitions.hex_a3.hex_9e.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_UpperPlaceHolds
import Definitions.hex_6e.hex_c2.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_VandNSuccRight
import Definitions.hex_f5.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_VandNHcSeqEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColOpen
open Formalism.BasicNotions Formalism.L2.Col Formalism.LogVandermondeBounds.StandardLattice Formalism.HermitianLattices.FormalDegreeBoundsAlt Formalism.HermitianLatticesTheory Finset
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable {W : Wts X Pr.Word R} {Δ S : ℝ} {c : X.Tau → ℝ} {code : Pr.Word → ℕ → ℕ}

theorem Formalism.L2.GlobalTheoryTheory.ColOpen.vandN_hcSeq_eq (G : Grid W Δ S c code) (u : Pr.Word) (τ : X.Tau) :
    vandN (hcSeq W u τ) R.k = vandN (colU R.k (c τ) Δ (code u) (hcSeq W u τ 0) (hcSeq W u τ (R.k - 1))) R.k := by sorry
