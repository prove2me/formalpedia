-- Prove2me | Theorems.hex_d9.hex_71.Thm_GlobalTheory_SerSys_Opp_map_conj
-- name    : GlobalTheory.SerSys.Opp.map_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:33.870163+00:00
-- url     : https://prove2.me/theorems/d971feb7-37ab-5a0b-9e9b-02b607ec87fe
-- title:
--   Opp: map conj
-- statement:
--   The Opp construction uses the map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesEqOfOpposite.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesEqOfOpposite.lean#L26-L31

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqOfOpposite
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Opp
open GlobalTheory.GLq.Opp
open MonoidAlgebra

theorem GlobalTheory.SerSys.Opp.map_conj {G : Type} [Group G] (p : G) (a : MonoidAlgebra ℂ G) :
    mapDomainAlgHom ℂ ℂ (MulAut.conj p).toMonoidHom a = single p 1 * a * single p⁻¹ 1 := by sorry
