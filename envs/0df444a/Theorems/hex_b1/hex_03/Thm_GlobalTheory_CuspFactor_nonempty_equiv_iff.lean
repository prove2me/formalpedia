-- Prove2me | Theorems.hex_b1.hex_03.Thm_GlobalTheory_CuspFactor_nonempty_equiv_iff
-- name    : GlobalTheory.CuspFactor.nonempty_equiv_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:26.613602+00:00
-- url     : https://prove2.me/theorems/b103329b-d3ff-542a-abd8-3d93e2048367
-- title:
--   Cusp Factor: nonempty equiv iff
-- statement:
--   The Cusp Factor construction uses the nonempty equiv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L96-L100

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CuspFactor.nonempty_equiv_iff (ρ : Representation ℂ G W) (ρ' : Representation ℂ G W') :
    Nonempty (ρ.Equiv ρ') ↔ Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] ρ'.asModule) := by sorry
