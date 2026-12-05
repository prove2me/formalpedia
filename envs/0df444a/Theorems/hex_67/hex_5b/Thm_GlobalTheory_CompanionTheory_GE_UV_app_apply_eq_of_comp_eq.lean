-- Prove2me | Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_GE_UV_app_apply_eq_of_comp_eq
-- name    : GlobalTheory.CompanionTheory.GE.UV.app_apply_eq_of_comp_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:59:04.426604+00:00
-- url     : https://prove2.me/theorems/675bb884-b079-50be-b863-0faeea796861
-- title:
--   UV: app apply eq of comp eq
-- statement:
--   The UV construction uses the app apply eq of comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSequenceOperatorSequence.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSequenceOperatorSequence.lean#L22-L25

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_2f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV

theorem GlobalTheory.CompanionTheory.GE.UV.app_apply_eq_of_comp_eq {X : Scheme.{0}} {A B B' C : X.Modules} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ B') (g' : B' ⟶ C) (h : f ≫ g = f' ≫ g') (U : X.Opens) (x : Γ(A, U)) :
    g.app U (f.app U x) = g'.app U (f'.app U x) := by sorry
