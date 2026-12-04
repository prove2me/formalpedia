-- Prove2me | Theorems.hex_5f.hex_1c.Thm_GlobalTheory_CompanionTheory_FormalAlg_exists_iso_pull_pull
-- name    : GlobalTheory.CompanionTheory.FormalAlg.exists_iso_pull_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:58:50.440538+00:00
-- url     : https://prove2.me/theorems/5f1c24e6-a637-5bf1-989b-0bc7571f6a2c
-- title:
--   Formal Alg: exists iso pull pull
-- statement:
--   The Formal Alg construction uses the exists iso pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L119-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L119-L143

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.exists_iso_pull_pull {R : Type} [CommRing R] {M : ℕ} {Y C : Scheme.{0}} {L : LB Y}
    (f : Y ⟶ Spec (CommRingCat.of R)) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
    (j : C ⟶ PSpace R M) (b : Y ⟶ C) (h : b ≫ j = toProj f s hs) :
    ∃ w : LB.Iso (((O1 R M).pull j).pull b) L, w.IsGen ∧
      ∀ l, SecMaps w (Cartier.secPull (Cartier.secPull (coord R M l) j) b) (s l) := by sorry
