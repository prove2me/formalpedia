-- Prove2me | Theorems.hex_69.hex_5a.Thm_P2M_GlobalTheory_InvAlg_ker_eval__c968114581cb
-- name    : P2M_GlobalTheory_InvAlg_ker_eval__c968114581cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:22:54.691017+00:00
-- url     : https://prove2.me/theorems/695af80f-f536-5a72-a3e5-0a5eee6d7638
-- title:
--   P2 M Global Theory Inv Alg ker eval  c968114581cb: P2 M Global Theory Inv Alg ker eval  c968114581cb
-- statement:
--   The P2 M Global Theory Inv Alg ker eval  c968114581cb construction uses the P2 M Global Theory Inv Alg ker eval  c968114581cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionGaloisInvariantsAgreeModMaxIdealPow.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletionGaloisInvariantsAgreeModMaxIdealPow.lean#L17-L30

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionMapInvariantsStatement
import Definitions.hex_05.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionRingInjectiveInvariantsOfModuleStatement
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorGaloisInjectiveInvariantsStatement
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsosStatement
import Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionGaloisInvariantsAgreeModMaxIdealPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem P2M_GlobalTheory_InvAlg_ker_eval__c968114581cb {A : Type} [CommRing A] [IsNoetherianRing A] (J : Ideal A) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ J n) = (J ^ n).map (algebraMap A (AdicCompletion J A)) := by sorry

alias «GlobalTheory».«InvAlg».«ker_evalₐ» := P2M_GlobalTheory_InvAlg_ker_eval__c968114581cb
