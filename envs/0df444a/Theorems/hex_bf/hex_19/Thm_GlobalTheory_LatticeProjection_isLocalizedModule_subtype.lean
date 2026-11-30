-- Prove2me | Theorems.hex_bf.hex_19.Thm_GlobalTheory_LatticeProjection_isLocalizedModule_subtype
-- name    : GlobalTheory.LatticeProjection.isLocalizedModule_subtype
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:28:18.638138+00:00
-- url     : https://prove2.me/theorems/bf1941e0-7050-5387-bb03-436ac98a35e8
-- title:
--   Lattice Projection: is Localized Module subtype
-- statement:
--   The Lattice Projection construction uses the is Localized Module subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMatrixProjectionSelfDualLattices.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMatrixProjectionSelfDualLattices.lean#L11-L20

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_0a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixProjectionSelfDualLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.LatticeProjection

theorem GlobalTheory.LatticeProjection.isLocalizedModule_subtype {O E V : Type*} [CommRing O] [IsDomain O] [Field E] [Algebra O E]
    [IsFractionRing O E] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
    (B : Submodule O V) (hB : Submodule.span E (B : Set V) = ⊤) :
    IsLocalizedModule (nonZeroDivisors O) B.subtype := by sorry
