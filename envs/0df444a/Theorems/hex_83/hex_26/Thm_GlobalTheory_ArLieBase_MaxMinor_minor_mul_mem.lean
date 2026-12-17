-- Prove2me | Theorems.hex_83.hex_26.Thm_GlobalTheory_ArLieBase_MaxMinor_minor_mul_mem
-- name    : GlobalTheory.ArLieBase.MaxMinor.minor_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:30.141893+00:00
-- url     : https://prove2.me/theorems/832630d1-4117-586f-bf37-4c099abcfb52
-- title:
--   Max Minor: minor mul mem
-- statement:
--   The Max Minor construction uses the minor mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveModuleRankGenericSpread.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveModuleRankGenericSpread.lean#L102-L109

import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArLieBase GlobalTheory.ArLieBase.MaxMinor
open Matrix Polynomial

theorem GlobalTheory.ArLieBase.MaxMinor.minor_mul_mem {R : Type} [CommRing R] {a b c r : ℕ} (C : Matrix (Fin a) (Fin b) R)
    (Y : Matrix (Fin b) (Fin c) R) (I : Fin r → Fin a) (K : Fin r → Fin c) :
    ((C * Y).submatrix I K).det ∈
      Ideal.span (Set.range fun p : (Fin r → Fin b) × (Fin r → Fin c) => (Y.submatrix p.1 p.2).det) := by sorry
