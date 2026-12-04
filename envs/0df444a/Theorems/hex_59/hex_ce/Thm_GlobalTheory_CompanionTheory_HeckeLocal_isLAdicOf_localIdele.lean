-- Prove2me | Theorems.hex_59.hex_ce.Thm_GlobalTheory_CompanionTheory_HeckeLocal_isLAdicOf_localIdele
-- name    : GlobalTheory.CompanionTheory.HeckeLocal.isLAdicOf_localIdele
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:17.205466+00:00
-- url     : https://prove2.me/theorems/59ce2753-81a5-52b9-a6b5-c7cd2608b4e6
-- title:
--   Hecke Local: is LAdic Of local Idele
-- statement:
--   The Hecke Local construction uses the is LAdic Of local Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisCharacterArtinCompat.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisCharacterArtinCompat.lean#L13-L19

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_88.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCharacterArtinCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeLocal

theorem GlobalTheory.CompanionTheory.HeckeLocal.isLAdicOf_localIdele {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (art : Ideles E →* Gab E Ω) (χ : HChar E) (n : (E →+* ℂ) → ℤ)
    (μ : G E Ω →* (Qbar l)ˣ) (h : IsLAdicOf art ι χ n μ) (w : HeightOneSpectrum (𝓞 E))
    (x : (w.adicCompletion E)ˣ) (σ : G E Ω) (hx : art (localIdele E w x) = toAb E Ω σ) :
    ((μ σ : (Qbar l)ˣ) : Qbar l) =
      ι.symm (((χ.1 (localIdele E w x) : ℂˣ) : ℂ)) * locPow ι n w (x : w.adicCompletion E) := by sorry
