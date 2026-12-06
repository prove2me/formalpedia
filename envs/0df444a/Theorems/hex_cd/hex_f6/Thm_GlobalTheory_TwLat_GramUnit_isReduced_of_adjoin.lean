-- Prove2me | Theorems.hex_cd.hex_f6.Thm_GlobalTheory_TwLat_GramUnit_isReduced_of_adjoin
-- name    : GlobalTheory.TwLat.GramUnit.isReduced_of_adjoin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:11:26.806581+00:00
-- url     : https://prove2.me/theorems/cdf61de3-dc91-5219-9c39-e69fb88d22ff
-- title:
--   Gram Unit: is Reduced of adjoin
-- statement:
--   The Gram Unit construction uses the is Reduced of adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparableElementBasisIntegral.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeparableElementBasisIntegral.lean#L13-L27

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMulEqZeroImp
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableElementBasisIntegral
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
open GlobalTheory GlobalTheory.TwLat GlobalTheory.TwLat.GramUnit

theorem GlobalTheory.TwLat.GramUnit.isReduced_of_adjoin {F A : Type} [Field F] [CommRing A] [Algebra F A] [Module.Finite F A]
    (u : A) (P : F[X]) (hP : P.Separable) (hu : aeval u P = 0) (hadj : Algebra.adjoin F {u} = ⊤) :
    IsReduced A := by sorry
