-- Prove2me | Theorems.hex_b5.hex_4f.Thm_GlobalTheory_ShFam_GalCarry_grSq_submatrix_cast
-- name    : GlobalTheory.ShFam.GalCarry.grSq_submatrix_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:00.287556+00:00
-- url     : https://prove2.me/theorems/b54fa340-d178-523e-a7d3-5d4557bdfd2c
-- title:
--   Gal Carry: gr Sq submatrix cast
-- statement:
--   The Gal Carry construction uses the gr Sq submatrix cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedGenericRelationDegrees.lean#L12-L15

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_e3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGenericRelationDegrees
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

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
open GlobalTheory.ShFam GlobalTheory.GradedNorm GlobalTheory.ProjVar.Var

theorem GlobalTheory.ShFam.GalCarry.grSq_submatrix_cast {m m' : ℕ} (h : m = m') (M : Matrix (Fin m') (Fin m') ℂ) (i : Fin m) :
    grSq (M.submatrix (Fin.cast h) (Fin.cast h)) i = grSq M (Fin.cast h i) := by sorry
