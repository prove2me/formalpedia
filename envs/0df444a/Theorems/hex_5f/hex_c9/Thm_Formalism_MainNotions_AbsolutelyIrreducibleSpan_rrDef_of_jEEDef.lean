-- Prove2me | Theorems.hex_5f.hex_c9.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_rrDef_of_jEEDef
-- name    : Formalism.MainNotions.AbsolutelyIrreducibleSpan.rrDef_of_jEEDef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:46:04.967982+00:00
-- url     : https://prove2.me/theorems/5fc9ad68-53b9-5554-9a6e-335b4cac6804
-- title:
--   Absolutely Irreducible Span: rr Def of j EEDef
-- statement:
--   The Absolutely Irreducible Span construction uses the rr Def of j EEDef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbsolutelyIrreducibleSpan.lean#L731-L735
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AbsolutelyIrreducibleSpan.lean#L731-L735

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.AbsolutelyIrreducibleSpan
open Formalism.BasicNotions
attribute [instance] Lev.nEE Lev.iEE Lev.fEE
open Formalism.BasicNotions.TH (Ix Mat ProvA)
attribute [instance] ThetaTh.aAF ThetaTh.mAF
attribute [instance] LocV.finDat LocV.aPD LocV.mPD LocV.aMS LocV.mMS
variable (D : D7) {V : Lev D} {A : AmbForm D V.S}

theorem Formalism.MainNotions.AbsolutelyIrreducibleSpan.rrDef_of_jEEDef {X : LocV D V A} (h : Conclusion1 D X) (hJ : JEEDef D X) (hR : V.S.RRDef) : RRDef D X := by sorry
