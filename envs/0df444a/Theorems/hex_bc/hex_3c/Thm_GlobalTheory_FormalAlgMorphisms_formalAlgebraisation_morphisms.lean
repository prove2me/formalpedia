-- Prove2me | Theorems.hex_bc.hex_3c.Thm_GlobalTheory_FormalAlgMorphisms_formalAlgebraisation_morphisms
-- name    : GlobalTheory.FormalAlgMorphisms.formalAlgebraisation_morphisms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:10:30.294326+00:00
-- url     : https://prove2.me/theorems/bc3c1928-66c9-5b9d-9479-f870f9f52352
-- title:
--   Formal Alg Morphisms: formal Algebraisation morphisms
-- statement:
--   The Formal Alg Morphisms construction uses the formal Algebraisation morphisms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalAlgebraisationMorphisms.lean#L35-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalAlgebraisationMorphisms.lean#L35-L94

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_76.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationTowerStatement
import Definitions.hex_28.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckExistenceClosedSubschemesSeparatedStatement
import Definitions.hex_74.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismEqOfEqOnThickeningsStatement
import Definitions.hex_99.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfProperIsIsoOnReductionsStatement
import Definitions.hex_8f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationMorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalAlgMorphisms
variable {R : Type} [CommRing R]

theorem GlobalTheory.FormalAlgMorphisms.formalAlgebraisation_morphisms : GlobalTheory.Published.FormalAlgebraisation.Morphisms := by sorry
