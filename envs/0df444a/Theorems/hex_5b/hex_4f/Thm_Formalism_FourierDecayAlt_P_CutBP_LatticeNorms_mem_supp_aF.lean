-- Prove2me | Theorems.hex_5b.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_mem_supp_aF
-- name    : Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.mem_supp_aF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:05:56.491772+00:00
-- url     : https://prove2.me/theorems/5b4f074e-6469-5efc-ace4-3a0b63dffcb3
-- title:
--   Lattice Norms: mem supp a F
-- statement:
--   The Lattice Norms construction uses the mem supp a F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L74-L80

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Formalism.FourierDecayAlt.P.CutBP.LatticeNorms

theorem Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.mem_supp_aF {n : ℕ} (S : Finset (Finset (Fin n))) (co : Finset (Fin n) → ℂ) (ν : Fin n → ℤ)
    (hν : ν ∈ (aF S co).support) : ∃ I ∈ S, ν = eI I := by sorry
