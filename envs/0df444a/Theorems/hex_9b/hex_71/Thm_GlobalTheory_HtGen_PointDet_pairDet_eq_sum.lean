-- Prove2me | Theorems.hex_9b.hex_71.Thm_GlobalTheory_HtGen_PointDet_pairDet_eq_sum
-- name    : GlobalTheory.HtGen.PointDet.pairDet_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:36:43.243039+00:00
-- url     : https://prove2.me/theorems/9b71e60c-639d-513a-b959-4dd18c1488c6
-- title:
--   Point Det: pair Det eq sum
-- statement:
--   The Point Det construction uses the pair Det eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisTorsionCount.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisTorsionCount.lean#L21-L37

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_36.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCharsStatement
import Definitions.hex_e0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisChangeTorsionStatement
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantPerturbationBoundStatement
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNormsStatement
import Definitions.hex_2e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousPolysTangentBasis
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_6e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HtGen.PointDet
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HtGen.PointDet.pairDet_eq_sum {C J : Type} [CommRing C] {g m k : ℕ} (h : J → Fin g → C) (a : Fin m → Fin g → C)
    (hk : k ≤ m) (σ : Fin k → J) :
    pairDet h a hk σ = ∑ s : Fin k → Fin g, (∏ i, h (σ i) (s i)) * minor a hk s := by sorry
