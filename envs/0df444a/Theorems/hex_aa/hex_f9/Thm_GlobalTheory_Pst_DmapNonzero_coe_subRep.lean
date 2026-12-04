-- Prove2me | Theorems.hex_aa.hex_f9.Thm_GlobalTheory_Pst_DmapNonzero_coe_subRep
-- name    : GlobalTheory.Pst.DmapNonzero.coe_subRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:57:57.406217+00:00
-- url     : https://prove2.me/theorems/aaf9b997-eed8-5d7b-8be0-2ee0384ad3b9
-- title:
--   Dmap Nonzero: coe sub Rep
-- statement:
--   The Dmap Nonzero construction uses the coe sub Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DpstRankLeDimension.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DpstRankLeDimension.lean#L21-L22

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.DmapNonzero
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K : FinExt l} {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.Pst.DmapNonzero.coe_subRep (ρ : Representation LL ↥(GK K) V) (S : Submodule LL V)
    (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S) (g : ↥(GK K)) (v : ↥S) : ((subRep ρ S hS g v : ↥S) : V) = ρ g v := by sorry

attribute [defeq] GlobalTheory.Pst.DmapNonzero.coe_subRep
