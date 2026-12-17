-- Prove2me | Theorems.hex_59.hex_d8.Thm_GlobalTheory_LatChain_sum_succ_sub_castSucc_eq
-- name    : GlobalTheory.LatChain.sum_succ_sub_castSucc_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:45:03.477485+00:00
-- url     : https://prove2.me/theorems/59d88e5f-8d1a-5609-9376-31115cd5e597
-- title:
--   Lat Chain: sum succ sub cast Succ eq
-- statement:
--   The Lat Chain construction uses the sum succ sub cast Succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovesOfLinkedSections.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovesOfLinkedSections.lean#L20-L28

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_be.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVerticalCartierDivisorOfEquationsStatement
import Definitions.hex_d9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianBundleCanonicalOfVerticalStatement
import Definitions.hex_38.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorOfTensorSectionAddStatement
import Definitions.hex_ca.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalBundleClassInRadicalStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOnOversOfCanonicalVerticalStatement
import Definitions.hex_76.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovesOfLinkedSections
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain

theorem GlobalTheory.LatChain.sum_succ_sub_castSucc_eq : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  := by sorry
