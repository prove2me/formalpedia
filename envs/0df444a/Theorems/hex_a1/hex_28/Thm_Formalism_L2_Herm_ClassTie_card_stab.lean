-- Prove2me | Theorems.hex_a1.hex_28.Thm_Formalism_L2_Herm_ClassTie_card_stab
-- name    : Formalism.L2.Herm.ClassTie.card_stab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:12:40.112538+00:00
-- url     : https://prove2.me/theorems/a128239b-6020-4547-9f53-db2f5d9e8dbd
-- title:
--   Class Tie: card stab
-- statement:
--   The Class Tie construction uses the card stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/CoordinateLatticeSelfDual.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/CoordinateLatticeSelfDual.lean#L66-L72

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Herm
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Herm.ClassTie.card_stab {hc : CMData F E} {S : HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Af F))} {cls : Type} {stab : cls → Type}
    [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V} (X : ClassTie hc S Lb U stab lat) (c : cls) :
    Nat.card (stab c) = Nat.card {γ : UF hc S // bc (inclE (F := F) (Af F)) (γ : GL (Fin S.rank) E) ∈
      U.map (MulAut.conj (X.y c : GL (Fin S.rank) (E ⊗[F] Af F))).toMonoidHom} := by sorry
