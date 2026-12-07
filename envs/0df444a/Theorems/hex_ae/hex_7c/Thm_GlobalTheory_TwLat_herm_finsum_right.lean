-- Prove2me | Theorems.hex_ae.hex_7c.Thm_GlobalTheory_TwLat_herm_finsum_right
-- name    : GlobalTheory.TwLat.herm_finsum_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:52.174098+00:00
-- url     : https://prove2.me/theorems/ae7c2c23-2046-5d14-96d4-85062b844709
-- title:
--   Tw Lat: herm finsum right
-- statement:
--   The Tw Lat construction uses the herm finsum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEquivNormOneTorusNonsplit.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEquivNormOneTorusNonsplit.lean#L74-L79

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_89.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMatInjective
import Definitions.hex_67.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormLinearIsometryEqMulNormOneTorusStatement
import Definitions.hex_27.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsOfIsCompactClosureZpowersMulStatement
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersMulIntegralUnitStatement
import Definitions.hex_28.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEquivNormOneTorusNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat

theorem GlobalTheory.TwLat.herm_finsum_right {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K) (β y : B.A) {ι : Type} (s : Finset ι)
    (r : ι → K.E) (x : ι → B.A) :
    B.herm β y (∑ i ∈ s, r i • x i) = ∑ i ∈ s, K.c (r i) * B.herm β y (x i) := by sorry
