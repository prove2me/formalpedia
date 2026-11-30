-- Prove2me | Theorems.hex_50.hex_06.Thm_GlobalTheory_CompanionTheory_FormalAlg_secMono_mul
-- name    : GlobalTheory.CompanionTheory.FormalAlg.secMono_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:12:47.470853+00:00
-- url     : https://prove2.me/theorems/500686a2-1d0b-5399-a72c-651844dbf60d
-- title:
--   Formal Alg: sec Mono mul
-- statement:
--   The Formal Alg construction uses the sec Mono mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonzeroLocusSecMonoConst.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonzeroLocusSecMonoConst.lean#L53-L55

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_3e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubmoduleEqTopOfSupSmulOfIsNilpotent
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
variable {X Y : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.FormalAlg.secMono_mul : ∀ {X : Scheme.{0}} {L : LB X} {τ : Type} {d D : ℤ} {k : ℕ} (h : d * k = D) (a : τ → LB.Sec (pw L d)) (w₁ w₂ w₃ w₄ : Fin k → τ), (Finset.univ.val.map w₁ + Finset.univ.val.map w₂ = Finset.univ.val.map w₃ + Finset.univ.val.map w₄) → ∀ c, (secMono h a w₁).f c * (secMono h a w₂).f c = (secMono h a w₃).f c * (secMono h a w₄).f c := by sorry
