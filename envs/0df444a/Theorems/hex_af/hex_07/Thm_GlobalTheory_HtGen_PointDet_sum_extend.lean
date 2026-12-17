-- Prove2me | Theorems.hex_af.hex_07.Thm_GlobalTheory_HtGen_PointDet_sum_extend
-- name    : GlobalTheory.HtGen.PointDet.sum_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:32:19.081873+00:00
-- url     : https://prove2.me/theorems/af075896-facf-5e24-aa29-acee2871a662
-- title:
--   Point Det: sum extend
-- statement:
--   The Point Det construction uses the sum extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisTorsionCount.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentBasisTorsionCount.lean#L39-L46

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

theorem GlobalTheory.HtGen.PointDet.sum_extend {C : Type} [CommRing C] {m k : ℕ} (hk : k ≤ m) (cf : Fin k → C) (f : Fin m → C) :
    ∑ l', (fun l' : Fin m => if hl : (l' : ℕ) < k then cf ⟨l', hl⟩ else 0) l' * f l' =
      ∑ l : Fin k, cf l * f (Fin.castLE hk l) := by sorry
