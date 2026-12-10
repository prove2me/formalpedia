-- Prove2me | Theorems.hex_6f.hex_61.Thm_GlobalTheory_T_etale_of_formallyUnramified_standardSmooth_same_relDim
-- name    : GlobalTheory.T.etale_of_formallyUnramified_standardSmooth_same_relDim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:33:08.072975+00:00
-- url     : https://prove2.me/theorems/6f61fdf2-8e76-5495-b4ba-50f9a7fa265e
-- title:
--   T: etale of formally Unramified standard Smooth same rel Dim
-- statement:
--   The T construction uses the etale of formally Unramified standard Smooth same rel Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement.lean#L11-L12

import Mathlib
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDi
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_of_formallyUnramified_standardSmooth_same_relDim : ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] (g : ℕ), Algebra.IsStandardSmoothOfRelativeDimension g A B → Algebra.IsStandardSmoothOfRelativeDimension g A C → Algebra.FormallyUnramified B C → Algebra.Etale B C := by sorry
