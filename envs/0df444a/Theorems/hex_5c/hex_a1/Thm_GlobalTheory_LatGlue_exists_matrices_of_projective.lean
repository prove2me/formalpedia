-- Prove2me | Theorems.hex_5c.hex_a1.Thm_GlobalTheory_LatGlue_exists_matrices_of_projective
-- name    : GlobalTheory.LatGlue.exists_matrices_of_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:41.899513+00:00
-- url     : https://prove2.me/theorems/5ca12716-eb24-5d7b-9ccf-7499ce6f352f
-- title:
--   Lat Glue: exists matrices of projective
-- statement:
--   The Lat Glue construction uses the exists matrices of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticesFamily.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DescendedLatticesFamily.lean#L16-L30

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMapMemLocalSpan
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedLatticesFamily
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent GlobalTheory.LatGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG)
open GlobalTheory GlobalTheory.LatGlue

theorem GlobalTheory.LatGlue.exists_matrices_of_projective {R : Type} [CommRing R] {h : ℕ} (P : Submodule R (Fin h → R))
    [Module.Finite R P] [Module.Projective R P] (c : R) (hc : ∀ x : Fin h → R, c • x ∈ P) :
    ∃ (m : ℕ) (S : Matrix (Fin m) (Fin h) R) (Q : Matrix (Fin h) (Fin m) R),
      (∀ j, (fun i => Q i j) ∈ P) ∧ (∀ u ∈ P, ∃ r : Fin m → R, S.mulVec u = c • r) ∧
        ∀ x : Fin h → R, Q.mulVec (S.mulVec x) = c • x := by sorry
