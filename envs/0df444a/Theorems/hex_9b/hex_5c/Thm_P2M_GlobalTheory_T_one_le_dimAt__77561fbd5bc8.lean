-- Prove2me | Theorems.hex_9b.hex_5c.Thm_P2M_GlobalTheory_T_one_le_dimAt__77561fbd5bc8
-- name    : P2M_GlobalTheory_T_one_le_dimAt__77561fbd5bc8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:32:47.021023+00:00
-- url     : https://prove2.me/theorems/9b5c3134-3154-586b-8804-4b9b8d77be38
-- title:
--   P2 M Global Theory T one le dim At  77561fbd5bc8: P2 M Global Theory T one le dim At  77561fbd5bc8
-- statement:
--   The P2 M Global Theory T one le dim At  77561fbd5bc8 construction uses the P2 M Global Theory T one le dim At  77561fbd5bc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeDimAtStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeDimAtStatement.lean#L10-L11

import Mathlib
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeDimAt
import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_5e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeDimAtStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_one_le_dimAt__77561fbd5bc8 : ∀ (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau), 1 ≤ GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.dimAt D i τ := by sorry

alias «GlobalTheory».«T».«one_le_dimAt'» := P2M_GlobalTheory_T_one_le_dimAt__77561fbd5bc8
