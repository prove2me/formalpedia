-- Prove2me | Theorems.hex_d9.hex_79.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_V__8a9ca2d9ff53
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_V__8a9ca2d9ff53
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:48.403768+00:00
-- url     : https://prove2.me/theorems/d979227d-4091-5331-8529-5608f93c586b
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I V  8a9ca2d9ff53: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I V  8a9ca2d9ff53
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I V  8a9ca2d9ff53 construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I V  8a9ca2d9ff53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBlockActionInvariant.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBlockActionInvariant.lean#L60-L64

import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_V__8a9ca2d9ff53 (a : ℕ) (ha : a < ρ) (h : p + a < p + ρ) :
    eI k (p + ρ) ⟨p + a, h⟩ = U.eB k p ρ (Sum.inl (Sum.inr (eI k ρ ⟨a, ha⟩))) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«eI_V'» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_V__8a9ca2d9ff53
