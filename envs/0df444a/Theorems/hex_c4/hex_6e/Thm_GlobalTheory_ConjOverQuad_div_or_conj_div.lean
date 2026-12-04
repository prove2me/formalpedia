-- Prove2me | Theorems.hex_c4.hex_6e.Thm_GlobalTheory_ConjOverQuad_div_or_conj_div
-- name    : GlobalTheory.ConjOverQuad.div_or_conj_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:02:13.68232+00:00
-- url     : https://prove2.me/theorems/c46ed8f1-1f2d-5d75-92e4-775764d4025a
-- title:
--   Conj Over Quad: div or conj div
-- statement:
--   The Conj Over Quad construction uses the div or conj div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderEqOrSmulUnderEq.lean#L38-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderEqOrSmulUnderEq.lean#L38-L62

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped Pointwise
open GlobalTheory GlobalTheory.ConjOverQuad
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ConjOverQuad.div_or_conj_div : ∀ (D : D7) (P : Formalism.L2.Host.PiBar D.host) (k : Fin 2) (w : HeightOneSpectrum (𝓞 D.host.E)), ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ w.asIdeal → P.Div k w ∨ ∃ w' : HeightOneSpectrum (𝓞 D.host.E), P.Div k w' ∧ w'.asIdeal = Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) w.asIdeal := by sorry
