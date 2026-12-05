-- Prove2me | Theorems.hex_d6.hex_b6.Thm_P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8
-- name    : P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:01:55.680944+00:00
-- url     : https://prove2.me/theorems/d6b69ff3-9d06-5e45-abfb-7caaf5f937ed
-- title:
--   P2 M Global Theory Companion Theory GE Comb map sup  a0755a84a7e8: P2 M Global Theory Companion Theory GE Comb map sup  a0755a84a7e8
-- statement:
--   The P2 M Global Theory Companion Theory GE Comb map sup  a0755a84a7e8 construction uses the P2 M Global Theory Companion Theory GE Comb map sup  a0755a84a7e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesClosedSystem.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinReesClosedSystem.lean#L104-L107

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}

theorem P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8 (D : Subobject E) (a b : Subobject (D : X.Modules)) :
    (Subobject.map D.arrow).obj (a ⊔ b) =
      (Subobject.map D.arrow).obj a ⊔ (Subobject.map D.arrow).obj b := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«Comb».«map_sup'» := P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8
