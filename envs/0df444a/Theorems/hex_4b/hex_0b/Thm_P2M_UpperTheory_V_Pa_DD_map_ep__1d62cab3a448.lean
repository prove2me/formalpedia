-- Prove2me | Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
-- name    : P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:37.273052+00:00
-- url     : https://prove2.me/theorems/4b0b5211-9c3d-44f6-b3e5-0972f939cab2
-- title:
--   P2 M Upper Theory V Pa DD map ep  1d62cab3a448: P2 M Upper Theory V Pa DD map ep  1d62cab3a448
-- statement:
--   The P2 M Upper Theory V Pa DD map ep  1d62cab3a448 construction uses the P2 M Upper Theory V Pa DD map ep  1d62cab3a448 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/MapEta.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/MapEta.lean#L29-L29

import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {A X X' : Type} [CommRing A] [CommRing X] [CommRing X'] [Algebra A X] [Algebra A X'] (g : ℕ) (f : X →ₐ[A] X')
  (x : DD X g)

theorem P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448 (j) : (DD.map g f x).ep' j = f (x.ep' j) := by sorry

alias «UpperTheory».«V».«Pa».«DD».«map_ep'» := P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448

attribute [defeq] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
