-- Prove2me | Theorems.hex_6d.hex_96.Thm_Formalism_FourierDecayAlt_P_WordMonicExtraction_lead_c
-- name    : Formalism.FourierDecayAlt.P.WordMonicExtraction.lead_c
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:54:59.032807+00:00
-- url     : https://prove2.me/theorems/6d963773-aa4d-4756-8f5a-d1f9b65c13c5
-- title:
--   Word Monic Extraction: lead c
-- statement:
--   The Word Monic Extraction construction uses the lead c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordMonicExtraction.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordMonicExtraction.lean#L38-L60

import Definitions.hex_2f.hex_45.Def_Formalism_HermitianCurvature_LevelRecursionCondNeeded
import Definitions.hex_7c.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordMonicExtraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WordMonicExtraction
open Finset Polynomial Formalism.FourierDecayAlt.F7

theorem Formalism.FourierDecayAlt.P.WordMonicExtraction.lead_c {V : Type} [AddCommGroup V] [Module ℂ V] (d : ℕ) (y : Fin (d + 1) → ℝ)
    (hy : Function.Injective y) (c : Fin (d + 1) → V) :
    c (Fin.last d) = ∑ j, ((lagCo y j : ℝ) : ℂ) • ∑ k : Fin (d + 1), ((y j : ℂ) ^ (k : ℕ)) • c k := by sorry
