-- Prove2me | Theorems.hex_64.hex_e5.Thm_PositivityTheory_PfSWUS_SwsHwfin_image_eq
-- name    : PositivityTheory.PfSWUS.SwsHwfin.image_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:47:22.56114+00:00
-- url     : https://prove2.me/theorems/64e5201d-be9d-5bfb-96a1-e33ac6d4413f
-- title:
--   Sws Hwfin: image eq
-- statement:
--   The Sws Hwfin construction uses the image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/BlockMulVec/BotVBlk4MulVec.lean#L84-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/BlockMulVec/BotVBlk4MulVec.lean#L84-L106

import Definitions.hex_19.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_HWDefs
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharMulVecArtinianReduced
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrablePowerNormCompact
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_BlockMulVec_BotVBlk4MulVec
import Theorems.hex_6a.hex_b4.Thm_Formalism_DivisionValues_DivisorInequalityBounds_image_eq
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
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwsHwfin
open GlobalTheory.StdUnn NumberField IsDedekindDomain
variable {R : Type} {n : ℕ}

theorem PositivityTheory.PfSWUS.SwsHwfin.image_eq [CommRing R] (S : Subring R) (O : AddSubgroup (Fin n → R)) (hO : ∀ y, y ∈ O ↔ ∀ i, y i ∈ S)
    (b d A Bm : Matrix (Fin n) (Fin n) R) (Mk Mk' : Matrix (Fin (n + n)) (Fin (n + n)) R) (hkk : Mk * Mk' = 1)
    (hK : ∀ z : Fin (n + n) → R, (∀ j, z j ∈ S) ↔ ∀ j, (Mk *ᵥ z) j ∈ S)
    (hg : blk4 0 1 (-1) (-b) = blk4 A Bm 0 d * Mk) :
    {x | ∃ y ∈ O, ∃ y' ∈ O, x = y + b *ᵥ y'} = (fun y => d *ᵥ y) '' (O : Set (Fin n → R)) := by sorry
