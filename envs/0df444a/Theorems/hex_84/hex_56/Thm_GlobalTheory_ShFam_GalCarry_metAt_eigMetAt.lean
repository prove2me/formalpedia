-- Prove2me | Theorems.hex_84.hex_56.Thm_GlobalTheory_ShFam_GalCarry_metAt_eigMetAt
-- name    : GlobalTheory.ShFam.GalCarry.metAt_eigMetAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:06.815977+00:00
-- url     : https://prove2.me/theorems/84569977-225f-518a-817a-fe8b8c4e88eb
-- title:
--   Gal Carry: met At eig Met At
-- statement:
--   The Gal Carry construction uses the met At eig Met At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedMetricAtAllRadii.lean#L31-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedMetricAtAllRadii.lean#L31-L96

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedMetricAtAllRadii
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open Matrix GlobalTheory.GradedNorm

theorem GlobalTheory.ShFam.GalCarry.metAt_eigMetAt : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (T : Tw s.T.Z) (x x' : ToroidalCompactificationData s), (∀ σ y, x'.r σ y = x.r σ (T.pt y)) → (∀ σ y, T.MetAt y (x.eigMet σ) (x'.eigMet σ)) → (∀ σ y, ¬ LiesIn y (genBd s.T.Z) → T.MetAt y (x.hodge σ) (x'.hodge σ)) → ∀ σ (R : Option ℝ) y, T.MetAt y (x.eigMetAt σ R) (x'.eigMetAt σ R) := by sorry
