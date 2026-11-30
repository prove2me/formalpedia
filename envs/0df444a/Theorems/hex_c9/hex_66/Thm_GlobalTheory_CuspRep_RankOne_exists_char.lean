-- Prove2me | Theorems.hex_c9.hex_66.Thm_GlobalTheory_CuspRep_RankOne_exists_char
-- name    : GlobalTheory.CuspRep.RankOne.exists_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:15:30.116152+00:00
-- url     : https://prove2.me/theorems/c96698d2-9122-554a-bae5-0fe7c291bffd
-- title:
--   Rank One: exists char
-- statement:
--   The Rank One construction uses the exists char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinGLMemOfPow.lean#L247-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinGLMemOfPow.lean#L247-L256

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.RankOne.exists_char (π : CuspSub E 1) : ∃ ω : GA E 1 →* ℂˣ, ∀ g, ∀ ψ ∈ π.V, rt E 1 g ψ = ((ω g : ℂˣ) : ℂ) • ψ := by sorry
