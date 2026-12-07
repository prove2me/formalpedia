-- Prove2me | Theorems.hex_cf.hex_e0.Thm_P2M_GlobalTheory_GenRepD_rho_smul__fdad17b2d5e7
-- name    : P2M_GlobalTheory_GenRepD_rho_smul__fdad17b2d5e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:41:38.723355+00:00
-- url     : https://prove2.me/theorems/cfe04d2a-bdab-59f0-93cd-94d8760e3e9d
-- title:
--   P2 M Global Theory Gen Rep D rho smul  fdad17b2d5e7: P2 M Global Theory Gen Rep D rho smul  fdad17b2d5e7
-- statement:
--   The P2 M Global Theory Gen Rep D rho smul  fdad17b2d5e7 construction uses the P2 M Global Theory Gen Rep D rho smul  fdad17b2d5e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenuineSplittingAdelicSchwartzPlaceSignatu.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenuineSplittingAdelicSchwartzPlaceSignatu.lean#L24-L27

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSchwartzGenuineUnitaryRepSignaturesStatement
import Definitions.hex_fc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicRepExtendingArchimedeanSchwartzRepStatement
import Definitions.hex_97.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorUnitaryAdelicL2Statement
import Definitions.hex_a8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoArchimedeanAdelicPureTensorStatement
import Definitions.hex_03.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoSplitArchimedeanFiniteStatement
import Definitions.hex_b5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenuineSplittingAdelicSchwartzPlaceSignatu
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.GenRepD

theorem P2M_GlobalTheory_GenRepD_rho_smul__fdad17b2d5e7 {R : Type} [CommRing R] [Invertible (2 : R)] {W : Type} [AddCommGroup W] [Module R W]
    {B : W → W → R} {κ : Type} [Fintype κ] (d : Darboux B κ) (ψ : AddChar R ℂ) (w : W) (c : ℂ) (φ : (κ → R) → ℂ) :
    d.rho ψ w (c • φ) = c • d.rho ψ w φ := by sorry

alias «GlobalTheory».«GenRepD».«rho_smul'» := P2M_GlobalTheory_GenRepD_rho_smul__fdad17b2d5e7
