-- Prove2me | Theorems.hex_69.hex_b5.Thm_GlobalTheory_Shin_PairPM_natCard_ext
-- name    : GlobalTheory.Shin.PairPM.natCard_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:56:35.773248+00:00
-- url     : https://prove2.me/theorems/69b57fc5-32ba-58ca-bd82-2a384360679e
-- title:
--   Pair PM: nat Card ext
-- statement:
--   The Pair PM construction uses the nat Card ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalGaloisPairingEqPmOnePrimeDegree.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalGaloisPairingEqPmOnePrimeDegree.lean#L24-L28

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_bf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumCuspMulStarChG
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotModEqOfLt
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesCuspidalCharacterGLFinStatement
import Definitions.hex_1b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesHarishChandraInductionStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLIsCharacterNormOneOfRegularStatement
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiGPairingEqChGPairingStatement
import Definitions.hex_ed.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingCuspidalCharacterGLRootPowerSumCharacterStatement
import Definitions.hex_98.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEqStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
import Definitions.hex_d1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGaloisPairingEqPmOnePrimeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PairPM

theorem GlobalTheory.Shin.PairPM.natCard_ext (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] :
    Nat.card F' = Nat.card F ^ Module.finrank F F' := by sorry
