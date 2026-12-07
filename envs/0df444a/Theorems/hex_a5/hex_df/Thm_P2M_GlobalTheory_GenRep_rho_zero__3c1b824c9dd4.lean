-- Prove2me | Theorems.hex_a5.hex_df.Thm_P2M_GlobalTheory_GenRep_rho_zero__3c1b824c9dd4
-- name    : P2M_GlobalTheory_GenRep_rho_zero__3c1b824c9dd4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:42.508485+00:00
-- url     : https://prove2.me/theorems/a5df8f34-1759-5e89-a51e-fab76cad93b7
-- title:
--   P2 M Global Theory Gen Rep rho zero  3c1b824c9dd4: P2 M Global Theory Gen Rep rho zero  3c1b824c9dd4
-- statement:
--   The P2 M Global Theory Gen Rep rho zero  3c1b824c9dd4 construction uses the P2 M Global Theory Gen Rep rho zero  3c1b824c9dd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchrodingerCompatibility.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchrodingerCompatibility.lean#L26-L29

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicRepExtendingArchimedeanSchwartzRepStatement
import Definitions.hex_97.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorUnitaryAdelicL2Statement
import Definitions.hex_a8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoArchimedeanAdelicPureTensorStatement
import Definitions.hex_03.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergRhoSplitArchimedeanFiniteStatement
import Definitions.hex_4d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftDarbouxAdelicSymplecticStatement
import Definitions.hex_56.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSchrodingerCompatibility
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
open GlobalTheory GlobalTheory.GenRep

theorem P2M_GlobalTheory_GenRep_rho_zero__3c1b824c9dd4 {R : Type} [CommRing R] [Invertible (2 : R)] {W : Type} [AddCommGroup W] [Module R W]
    {B : W → W → R} {κ : Type} [Fintype κ] (d : Darboux B κ) (ψ : AddChar R ℂ) (w : W) :
    d.rho ψ w 0 = 0 := by sorry

alias «GlobalTheory».«GenRep».«rho_zero'» := P2M_GlobalTheory_GenRep_rho_zero__3c1b824c9dd4
