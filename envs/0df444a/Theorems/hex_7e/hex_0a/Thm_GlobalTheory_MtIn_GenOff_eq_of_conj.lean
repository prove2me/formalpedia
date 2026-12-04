-- Prove2me | Theorems.hex_7e.hex_0a.Thm_GlobalTheory_MtIn_GenOff_eq_of_conj
-- name    : GlobalTheory.MtIn.GenOff.eq_of_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:21:27.956936+00:00
-- url     : https://prove2.me/theorems/7e0ab04a-d842-5e47-97b7-d3f5607b929b
-- title:
--   Gen Off: eq of conj
-- statement:
--   The Gen Off construction uses the eq of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqPlMapOfConj.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqPlMapOfConj.lean#L18-L23

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqPlMapOfConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn GlobalTheory.MtIn.GenOff

theorem GlobalTheory.MtIn.GenOff.eq_of_conj (D : D7) {w v u : PlE D.host} (hw : Formalism.BasicNotions.IsConjPl D.host w u) (hv : Formalism.BasicNotions.IsConjPl D.host v u) :
    w = v := by sorry
