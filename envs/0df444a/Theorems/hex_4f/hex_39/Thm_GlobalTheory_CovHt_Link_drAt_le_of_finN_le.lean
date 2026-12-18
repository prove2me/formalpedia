-- Prove2me | Theorems.hex_4f.hex_39.Thm_GlobalTheory_CovHt_Link_drAt_le_of_finN_le
-- name    : GlobalTheory.CovHt.Link.drAt_le_of_finN_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:53:35.681563+00:00
-- url     : https://prove2.me/theorems/4f396b8b-ffbe-57bf-9815-818f1fc3ffef
-- title:
--   Link: dr At le of fin N le
-- statement:
--   The Link construction uses the dr At le of fin N le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePlaceNormBoundIntegral.lean#L21-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePlaceNormBoundIntegral.lean#L21-L64

import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_02.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingPlaceExtensionStatement
import Definitions.hex_48.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugateStatement
import Definitions.hex_ca.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstEqFalseOfMemSupport
import Definitions.hex_6f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtSpMapEqDrViaStatement
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPowerStatement
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceNormBoundIntegral
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.drAt_le_of_finN_le : Hypotheses2 → HypothesesH → ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (f : (Φ.C k).Y.Fn), f ∈ (Φ.C k).Y.H0 ((Φ.C k).Lw la) → ∀ (p : ℕ) [Fact p.Prime] (a : ℝ), (∀ v : HeightOneSpectrum (𝓞 D.what₂.LL), (p : 𝓞 D.what₂.LL) ∈ v.asIdeal → ∀ e y, finN Φ k la v e y f ≤ NumberField.HeightOneSpectrum.adicAbv D.what₂.LL v (p : D.what₂.LL) ^ a) → ∀ (ι : AlgebraicClosure D.what₂.LL →+* ℂ_[p]) (y : AlgPt (Φ.C k).Y), drAt Φ k la p (spMap ι ≫ y.1) f ≤ (p : ℝ) ^ (-a) := by sorry
