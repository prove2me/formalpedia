-- Prove2me | Theorems.hex_76.hex_bb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_locK_le_of_span
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.locK_le_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:30.483159+00:00
-- url     : https://prove2.me/theorems/76bb47f7-3e7d-5d8e-a890-1e1ef4a32bec
-- title:
--   Etale Weight Gaps: loc K le of span
-- statement:
--   The Etale Weight Gaps construction uses the loc K le of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L259-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsIrreducibleLocToCompl.lean#L259-L275

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.locK_le_of_span (N : Submodule (𝓞 B.KO) (B.Cusp j ka))
    (hsp : Submodule.span B.KO (N : Set (B.Cusp j ka)) = ⊤) :
    X.locK la (X.Msup ka) ≤ X.locK la (X.emb ka N) := by sorry
