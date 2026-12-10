-- Prove2me | Theorems.hex_7a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_WzHeis_block_mul__ec538b77b005
-- name    : P2M_GlobalTheory_CompanionTheory_WzHeis_block_mul__ec538b77b005
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:37:58.443868+00:00
-- url     : https://prove2.me/theorems/7a336a72-85a6-5adb-a4a4-816663f200c8
-- title:
--   P2 M Global Theory Companion Theory Wz Heis block mul  ec538b77b005: P2 M Global Theory Companion Theory Wz Heis block mul  ec538b77b005
-- statement:
--   The P2 M Global Theory Companion Theory Wz Heis block mul  ec538b77b005 construction uses the P2 M Global Theory Companion Theory Wz Heis block mul  ec538b77b005 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefficientUnipotentLeviInvariance.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefficientUnipotentLeviInvariance.lean#L21-L26

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_07.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvariance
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WzHeis
variable {R : Type} [CommRing R] {n ρ p : ℕ} (hn : ρ + p = n)

theorem P2M_GlobalTheory_CompanionTheory_WzHeis_block_mul__ec538b77b005 (a a' : Matrix (Fin ρ) (Fin ρ) R) (b b' : Matrix (Fin ρ) (Fin p) R)
    (c c' : Matrix (Fin p) (Fin ρ) R) (d d' : Matrix (Fin p) (Fin p) R) :
    bl hn a b c d * bl hn a' b' c' d' =
      bl hn (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by sorry

alias «GlobalTheory».«CompanionTheory».«WzHeis».«block_mul₂» := P2M_GlobalTheory_CompanionTheory_WzHeis_block_mul__ec538b77b005
