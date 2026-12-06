-- Prove2me | Theorems.hex_92.hex_18.Thm_P2M_GlobalTheory_IsoDualChars_symplO_smul_right__82d251df06a5
-- name    : P2M_GlobalTheory_IsoDualChars_symplO_smul_right__82d251df06a5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:05:47.609472+00:00
-- url     : https://prove2.me/theorems/92184f42-4ff4-5672-9dc4-74f1fa0dacf5
-- title:
--   P2 M Global Theory Iso Dual Chars sympl O smul right  82d251df06a5: P2 M Global Theory Iso Dual Chars sympl O smul right  82d251df06a5
-- statement:
--   The P2 M Global Theory Iso Dual Chars sympl O smul right  82d251df06a5 construction uses the P2 M Global Theory Iso Dual Chars sympl O smul right  82d251df06a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicPartRationalCharactersAdelicMatrices.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicPartRationalCharactersAdelicMatrices.lean#L40-L43

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_44.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecompositionStatement
import Definitions.hex_e6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicDualMiddlePartsSymplecticOrthogonalStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicPartRationalCharactersAdelicMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoDualChars
variable {D : D7}

theorem P2M_GlobalTheory_IsoDualChars_symplO_smul_right__82d251df06a5 (S T : HSp D) (c : AF D.host.F) (x y : WO S T) :
    symplO S T x (c • y) = c * symplO S T x y := by sorry

alias «GlobalTheory».«IsoDualChars».«symplO_smul_right'» := P2M_GlobalTheory_IsoDualChars_symplO_smul_right__82d251df06a5
