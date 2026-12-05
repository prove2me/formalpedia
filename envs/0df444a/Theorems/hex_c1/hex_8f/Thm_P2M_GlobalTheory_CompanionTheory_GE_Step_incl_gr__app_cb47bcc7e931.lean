-- Prove2me | Theorems.hex_c1.hex_8f.Thm_P2M_GlobalTheory_CompanionTheory_GE_Step_incl_gr__app_cb47bcc7e931
-- name    : P2M_GlobalTheory_CompanionTheory_GE_Step_incl_gr__app_cb47bcc7e931
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:15:10.912702+00:00
-- url     : https://prove2.me/theorems/c18f9aff-5e03-5c97-a612-ef28048f0044
-- title:
--   P2 M Global Theory Companion Theory GE Step incl gr  app cb47bcc7e931: P2 M Global Theory Companion Theory GE Step incl gr  app cb47bcc7e931
-- statement:
--   The P2 M Global Theory Companion Theory GE Step incl gr  app cb47bcc7e931 construction uses the P2 M Global Theory Companion Theory GE Step incl gr  app cb47bcc7e931 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedPiecesGeneratedByIdealGenerators.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedPiecesGeneratedByIdealGenerators.lean#L34-L38

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_f9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step

theorem P2M_GlobalTheory_CompanionTheory_GE_Step_incl_gr__app_cb47bcc7e931 {X : Scheme.{0}} {P : X.Modules} {S : ℕ → Subobject P}
    (hS : ∀ e, S (e + 1) ≤ S e) (e : ℕ) (V : X.Opens) (y : Γ((lvl S (e + 1) : X.Modules), V)) :
    (grπ hS e).app V ((incl hS e).app V y) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«Step».«incl_grπ_app» := P2M_GlobalTheory_CompanionTheory_GE_Step_incl_gr__app_cb47bcc7e931
