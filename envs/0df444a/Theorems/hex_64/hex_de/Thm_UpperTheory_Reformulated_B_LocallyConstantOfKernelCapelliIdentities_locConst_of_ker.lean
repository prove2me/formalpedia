-- Prove2me | Theorems.hex_64.hex_de.Thm_UpperTheory_Reformulated_B_LocallyConstantOfKernelCapelliIdentities_locConst_of_ker
-- name    : UpperTheory.Reformulated.B.LocallyConstantOfKernelCapelliIdentities.locConst_of_ker
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:12:32.833207+00:00
-- url     : https://prove2.me/theorems/64deee04-3e53-4be1-8ffa-17bc8ca1ec31
-- title:
--   Locally Constant Of Kernel Capelli Identities: loc Const of ker
-- statement:
--   The Locally Constant Of Kernel Capelli Identities construction uses the loc Const of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocConstOfKer.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocConstOfKer.lean#L3-L16

import Mathlib
import Definitions.hex_1c.hex_e6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocConstOfKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.LocallyConstantOfKernelCapelliIdentities.locConst_of_ker :
    ∀ {G M : Type} [inst : Group G]
    [inst_1 : TopologicalSpace G] [IsTopologicalGroup G] [inst_3 : Group M] (χ : G →* M),
    IsOpen (↑χ.ker : Set G) → IsLocallyConstant (⇑χ : G → M) := by sorry
