-- Prove2me | Theorems.hex_b5.hex_a3.Thm_P2M_GlobalTheory_GenRep_rho_smul__c3572d1b288d
-- name    : P2M_GlobalTheory_GenRep_rho_smul__c3572d1b288d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:18.50658+00:00
-- url     : https://prove2.me/theorems/b5a3ff17-92fa-511a-8d91-66f96b108d2b
-- title:
--   P2 M Global Theory Gen Rep rho smul  c3572d1b288d: P2 M Global Theory Gen Rep rho smul  c3572d1b288d
-- statement:
--   The P2 M Global Theory Gen Rep rho smul  c3572d1b288d construction uses the P2 M Global Theory Gen Rep rho smul  c3572d1b288d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchrodingerCompatibility.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSchrodingerCompatibility.lean#L21-L24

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

theorem P2M_GlobalTheory_GenRep_rho_smul__c3572d1b288d {R : Type} [CommRing R] [Invertible (2 : R)] {W : Type} [AddCommGroup W] [Module R W]
    {B : W → W → R} {κ : Type} [Fintype κ] (d : Darboux B κ) (ψ : AddChar R ℂ) (w : W) (c : ℂ) (φ : (κ → R) → ℂ) :
    d.rho ψ w (c • φ) = c • d.rho ψ w φ := by sorry

alias «GlobalTheory».«GenRep».«rho_smul'» := P2M_GlobalTheory_GenRep_rho_smul__c3572d1b288d
