-- Prove2me | Theorems.hex_62.hex_ea.Thm_GlobalTheory_CompanionTheory_GE_RingCompat_topIso_inv_res
-- name    : GlobalTheory.CompanionTheory.GE.RingCompat.topIso_inv_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:01:59.074469+00:00
-- url     : https://prove2.me/theorems/62ea0afd-c11f-5bdf-a7f4-b37f7b903fc4
-- title:
--   Ring Compat: top Iso inv res
-- statement:
--   The Ring Compat construction uses the top Iso inv res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenRestrictionFunctionsCompatible.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenRestrictionFunctionsCompatible.lean#L22-L24

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_9d.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreSections
import Definitions.hex_a1.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenRestrictionFunctionsCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct Opposite
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.RingCompat
attribute [local instance] algebraOfOver

theorem GlobalTheory.CompanionTheory.GE.RingCompat.topIso_inv_res {X : Scheme.{0}} (V : X.Opens) (c : Γ(X, ⊤)) :
    V.topIso.inv (X.presheaf.map (homOfLE le_top : V ⟶ ⊤).op c) = V.ι.appTop c := by sorry
