-- Prove2me | Theorems.hex_9b.hex_f2.Thm_UpperTheory_V_Hi_Sp_uf_clOrd
-- name    : UpperTheory.V.Hi.Sp.uf_clOrd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:27.515251+00:00
-- url     : https://prove2.me/theorems/9bf2619d-ad5c-4a08-abde-5f2b8f724b67
-- title:
--   Sp: uf cl Ord
-- statement:
--   The Sp construction uses the uf cl Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/SpIntMulVec.lean#L99-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckeFixedLevelSpaces/SpIntMulVec.lean#L99-L135

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_54.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwahoriProUnipotentFiniteIndex
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_a0.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlEq
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {O Ω : Type}
    [CommRing O] [IsLocalRing O] [Field Ω] [Algebra O Ω] (W : WtRep X.I O Ω) {m : ℕ}
    (τ : X.Ub →* GL (Fin m) Ω)

theorem UpperTheory.V.Hi.Sp.uf_clOrd (φ : X.I.T →* Ωˣ) (c : ℕ) (U : Subgroup X.Ub)
    (h : ∀ a : X.I.P, ∀ F ∈ X.Cl τ W.ξ U c φ, X.UF m W a F ∈ X.Cl τ W.ξ U c φ) (a : X.I.P) (F)
    (hF : F ∈ X.ClOrd W τ U c φ) : X.UF m W a F ∈ X.ClOrd W τ U c φ := by sorry
