-- Prove2me | Theorems.hex_75.hex_0f.Thm_GlobalTheory_CompanionTheory_MM_LowerRows_lower_image_lat
-- name    : GlobalTheory.CompanionTheory.MM.LowerRows.lower_image_lat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:04:26.309208+00:00
-- url     : https://prove2.me/theorems/750fc9ac-773b-51f3-8061-1e5e0f9fe574
-- title:
--   Lower Rows: lower image lat
-- statement:
--   The Lower Rows construction uses the lower image lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeImageLowerBlocks.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeImageLowerBlocks.lean#L62-L76

import Mathlib
import Definitions.hex_54.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjOne
import Definitions.hex_c6.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeImageLowerBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.MM
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MM GlobalTheory.CompanionTheory.MM.LowerRows

theorem GlobalTheory.CompanionTheory.MM.LowerRows.lower_image_lat {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) {n : ℕ}
    (a b c d : Matrix (Fin n) (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E))
    (g : GL (Fin (n + n)) (HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) (hg : g.1 = blk4 a b c d)
    (hs : ∀ y, y ∈ latLoc F (stdLattice E (n + n)) v ↔ g.1 *ᵥ y ∈ latLoc F (stdLattice E (n + n)) v) :
    {x | ∃ y ∈ latLoc F (stdLattice E n) v, ∃ y' ∈ latLoc F (stdLattice E n) v, x = c.mulVec y + d.mulVec y'} =
      (latLoc F (stdLattice E n) v : Set (Fin n → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E)) := by sorry
