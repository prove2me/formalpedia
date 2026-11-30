-- Prove2me | Theorems.hex_4b.hex_0e.Thm_GlobalTheory_EtC_GeomZero_res_nsmul
-- name    : GlobalTheory.EtC.GeomZero.res_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:29:48.456618+00:00
-- url     : https://prove2.me/theorems/4b0e9605-5196-5ea9-a495-fae80525df82
-- title:
--   Geom Zero: res nsmul
-- statement:
--   The Geom Zero construction uses the res nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicPrimitiveVectorCompactRescale.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicPrimitiveVectorCompactRescale.lean#L16-L17

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_c0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPrimitiveVectorCompactRescale
import Theorems.hex_75.hex_c7.Thm_GlobalTheory_TwSec_res_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GeomZero

theorem GlobalTheory.EtC.GeomZero.res_nsmul {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (n : ℕ) (t : Sec F U) :
    Sec.res g (n • t) = n • Sec.res g t := by sorry
