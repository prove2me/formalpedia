-- Prove2me | Theorems.hex_4a.hex_b4.Thm_GlobalTheory_DivTransport_evVec_newBasis
-- name    : GlobalTheory.DivTransport.evVec_newBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:14.198471+00:00
-- url     : https://prove2.me/theorems/4ab43339-b370-516d-8800-ee95cd052c0b
-- title:
--   Div Transport: ev Vec new Basis
-- statement:
--   The Div Transport construction uses the ev Vec new Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L42-L52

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

theorem GlobalTheory.DivTransport.evVec_newBasis {m n : ℕ} (hr : m = n) (v : HeightOneSpectrum (𝓞 F))
    (φ : Matrix (Fin m) (Fin n) (Fv F v ⊗[F] E)) (B : Matrix (Fin n) (Fin n) (Af F ⊗[F] E))
    (z : Fin m → Af F ⊗[F] E) :
    evVec v (((φ.map (sgT E v) * B).submatrix id (Fin.cast hr)).mulVec z) =
      φ.mulVec (evVec v (B.mulVec fun i => z (Fin.cast hr.symm i))) := by sorry
