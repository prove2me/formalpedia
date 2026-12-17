-- Prove2me | Theorems.hex_71.hex_2d.Thm_P2M_GlobalTheory_TopFrameQ_abelian__smul_mem_cfeb7f27d97b
-- name    : P2M_GlobalTheory_TopFrameQ_abelian__smul_mem_cfeb7f27d97b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:37:22.103277+00:00
-- url     : https://prove2.me/theorems/712d8162-cfbf-5a3d-809b-a2febb7f3a70
-- title:
--   P2 M Global Theory Top Frame Q abelian  smul mem cfeb7f27d97b: P2 M Global Theory Top Frame Q abelian  smul mem cfeb7f27d97b
-- statement:
--   The P2 M Global Theory Top Frame Q abelian  smul mem cfeb7f27d97b construction uses the P2 M Global Theory Top Frame Q abelian  smul mem cfeb7f27d97b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTwistPrimeInvariantCongruentFrames.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepDatumTwistPrimeInvariantCongruentFrames.lean#L45-L46

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TopStep GlobalTheory.TopLaw
open GlobalTheory GlobalTheory.TopFrameQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_GlobalTheory_TopFrameQ_abelian__smul_mem_cfeb7f27d97b {n M : ℕ} {v : Sp E n} (h : abelian₂ P n M v) : ((qOf P : E) ^ M) • v ∈ stdAt E n P := by sorry

alias «GlobalTheory».«TopFrameQ».«abelian₂».«smul_mem» := P2M_GlobalTheory_TopFrameQ_abelian__smul_mem_cfeb7f27d97b
