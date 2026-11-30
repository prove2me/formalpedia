-- Prove2me | Theorems.hex_87.hex_92.Thm_UpperTheory_V_Hi_Frame_mem_lat
-- name    : UpperTheory.V.Hi.Frame.mem_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:19:55.441306+00:00
-- url     : https://prove2.me/theorems/8792fe1a-b4fd-49ec-a367-d61c7319bc0c
-- title:
--   Frame: mem lat
-- statement:
--   The Frame construction uses the mem lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/CtrlDefs.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/CtrlDefs.lean#L38-L39

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_41.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CtrlDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.Hi.Frame
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {Ω : Type} [Field Ω]
  {O : Type} [CommRing O] [IsLocalRing O] [Algebra O Ω] (m : ℕ) (W : WtRep X.I O Ω)

theorem UpperTheory.V.Hi.Frame.mem_lat (Λ : Submodule O Ω) (F : Fin m → X.Fn Ω (W.d + 1)) :
    F ∈ X.Lat m W Λ ↔ ∀ i g k, X.unt m W F i g k ∈ Λ := by sorry
