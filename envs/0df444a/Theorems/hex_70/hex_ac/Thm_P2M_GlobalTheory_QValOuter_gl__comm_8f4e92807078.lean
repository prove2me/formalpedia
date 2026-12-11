-- Prove2me | Theorems.hex_70.hex_ac.Thm_P2M_GlobalTheory_QValOuter_gl__comm_8f4e92807078
-- name    : P2M_GlobalTheory_QValOuter_gl__comm_8f4e92807078
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:51:51.592058+00:00
-- url     : https://prove2.me/theorems/70ac9a61-6040-5164-aaf9-32a24750c181
-- title:
--   P2 M Global Theory QVal Outer gl  comm 8f4e92807078: P2 M Global Theory QVal Outer gl  comm 8f4e92807078
-- statement:
--   The P2 M Global Theory QVal Outer gl  comm 8f4e92807078 construction uses the P2 M Global Theory QVal Outer gl  comm 8f4e92807078 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IteratedIntegralValueSuccPlacesOuter.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IteratedIntegralValueSuccPlacesOuter.lean#L24-L30

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_8e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSupportAconvPair
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_60.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValue
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawPeriodsLinearRelationsDoubleStep
import Definitions.hex_ef.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicTrivialAtPlacesSubgroupAntitone
import Definitions.hex_f6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOfOrth
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IteratedIntegralValueSuccPlacesOuter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QValOuter
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {S : Dbl2 ψ σ}

theorem P2M_GlobalTheory_QValOuter_gl__comm_8f4e92807078 (Q₀ Q' : QStep S) (hne : Q₀.q.v ≠ Q'.q.v) (a : GL (Q₀.n₂ ⊕ Fin (Q₀.c + 1)) Q₀.k)
    (b : GL (Q'.n₂ ⊕ Fin (Q'.c + 1)) Q'.k) : Q₀.gl₂ a * Q'.gl₂ b = Q'.gl₂ b * Q₀.gl₂ a := by sorry

alias «GlobalTheory».«QValOuter».«gl₂_comm» := P2M_GlobalTheory_QValOuter_gl__comm_8f4e92807078
