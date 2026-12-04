-- Prove2me | Theorems.hex_8c.hex_95.Thm_GlobalTheory_DivTransport_evVec_mulVec
-- name    : GlobalTheory.DivTransport.evVec_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:05.464812+00:00
-- url     : https://prove2.me/theorems/8c952c98-cd9d-5bbf-8fda-75770c0184b9
-- title:
--   Div Transport: ev Vec mul Vec
-- statement:
--   The Div Transport construction uses the ev Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L22-L26

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.DivTransport.evVec_mulVec {m n : Type} [Fintype n] (v : HeightOneSpectrum (𝓞 F))
    (A : Matrix m n (Af F ⊗[F] E)) (z : n → Af F ⊗[F] E) :
    evVec v (A.mulVec z) = (A.map (evF E v)).mulVec (evVec v z) := by sorry
