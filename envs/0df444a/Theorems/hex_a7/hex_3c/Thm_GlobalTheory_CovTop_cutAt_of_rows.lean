-- Prove2me | Theorems.hex_a7.hex_3c.Thm_GlobalTheory_CovTop_cutAt_of_rows
-- name    : GlobalTheory.CovTop.cutAt_of_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:15:39.075843+00:00
-- url     : https://prove2.me/theorems/a73cf715-c4db-5f22-a0c0-3526e2199a00
-- title:
--   Cov Top: cut At of rows
-- statement:
--   The Cov Top construction uses the cut At of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffBoundStatement.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CutoffBoundStatement.lean#L25-L33

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_09.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedProjectorIdempotentOfGroupAlgebraIdemStatement
import Definitions.hex_e2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedProjectorOrthogonalOfUnitaryActionStatement
import Definitions.hex_6b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSmulTwistedProjectorMemIntegralFormsStatement
import Definitions.hex_41.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupIdempotentCoefficientsStatement
import Definitions.hex_9b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationPreservesLatticeStatement
import Definitions.hex_51.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowInnerProductInvariantStatement
import Definitions.hex_01.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGroupOrderBoundStatement
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffBoundStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CovTop.cutAt_of_rows {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D}
    {Kc : Formalism.MainNotions.G.Consts} {Y0 : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y0 cX} {Csz : ℝ} (p : PtAt ex Csz)
    (hp : p.Rows) (ht : RecTied D L) (i : Fin D.R.m) (PP A : ℝ) (hN : HostNum D L PP A 3) : CutAt p i := by sorry
