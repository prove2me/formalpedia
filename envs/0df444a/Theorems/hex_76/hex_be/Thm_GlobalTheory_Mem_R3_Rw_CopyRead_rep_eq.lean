-- Prove2me | Theorems.hex_76.hex_be.Thm_GlobalTheory_Mem_R3_Rw_CopyRead_rep_eq
-- name    : GlobalTheory.Mem.R3.Rw.CopyRead.rep_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:23:00.562817+00:00
-- url     : https://prove2.me/theorems/76be0cb5-4b5b-53ce-b288-04c5fd408d0f
-- title:
--   Copy Read: rep eq
-- statement:
--   The Copy Read construction uses the rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RepOfHeq.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RepOfHeq.lean#L29-L34

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_42.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReadingInMovedRowData
import Definitions.hex_2c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSideReadingLevelZeroMoved
import Definitions.hex_52.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowIdentificationsRealRowSideOfChainComparison
import Definitions.hex_c6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdentificationTypeRepresentativesClasses
import Definitions.hex_43.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowBasisCongruenceLengthsOtherLaterStages
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepOfHeq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.CopyRead

theorem GlobalTheory.Mem.R3.Rw.CopyRead.rep_eq {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {S S' U : Set (Formalism.L2.NG.FinTyp L n)} (e : S = U) (e' : S' = U)
    {c : Formalism.L2.Col.FinTypCls S} {c' : Formalism.L2.Col.FinTypCls S'} {ρ : Formalism.L2.NG.FinTyp L n}
    (h : (Formalism.L2.Col.finTypRep S c).Iso ρ) (h' : (Formalism.L2.Col.finTypRep S' c').Iso ρ) :
    Formalism.L2.Col.finTypRep S c = Formalism.L2.Col.finTypRep S' c' := by sorry
